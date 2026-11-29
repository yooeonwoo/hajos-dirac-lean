/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import HajosDirac.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Data.Set.Finite.Lattice

@[expose] public section

/-!
# Complete subdivisions through order four

For order four, take a smallest induced subgraph that cannot be colored with three
colors. Every vertex in it has at least three neighbors. The induction below keeps
two disjoint connected root sets and counts each as a single neighbor.

If two ordinary vertices see both roots, a path between them gives four pairwise
adjacent connected sets. If there is no such path, restrict to one component.
Otherwise merge the two roots and promote the unique common neighbor when it exists.
The remaining vertices keep their neighbor counts, and their number decreases.

In each of the resulting branch sets, a tripod joins the three edge endpoints.
Joining corresponding arms gives the six paths of the subdivision.
-/

open SimpleGraph HajosConjecture

namespace HajosDirac

lemma tripodFirstHit {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (p : G.Walk u v) (hp : p.IsPath) (hv : v ∈ S) :
    ∃ t ∈ S, ∃ q : G.Walk u t, q.IsPath ∧ q.support ⊆ p.support ∧
      ∀ x ∈ q.support, x ∈ S → x = t := by
  classical
  induction p with
  | nil =>
    exact ⟨_, hv, .nil, .nil, fun _ h => h, by simp⟩
  | @cons u w v e p ih =>
    by_cases hu : u ∈ S
    · exact ⟨u, hu, .nil, .nil, by simp, by simp⟩
    · obtain ⟨t, ht, q, hq, hsub, hmeet⟩ := ih hp.of_cons hv
      refine ⟨t, ht, q.cons e, hq.cons (fun hx => ?_), ?_, ?_⟩
      · exact (Walk.cons_isPath_iff e p).mp hp |>.2 (hsub hx)
      · simpa using List.cons_subset_cons u hsub
      · intro x hx hs
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (hu hs).elim
        · exact hmeet x hx hs

lemma tripod {V : Type*} {G : SimpleGraph V} (hc : G.Connected) (a : Fin 3 → V) :
    ∃ (t : V) (p : ∀ i, G.Walk t (a i)), (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x, x ∈ (p i).support → x ∈ (p j).support → x = t := by
  classical
  obtain ⟨P, hP⟩ := hc.exists_isPath (a 0) (a 1)
  obtain ⟨Q, hQ⟩ := hc.exists_isPath (a 2) (a 0)
  obtain ⟨t, ht, b, hb, _, hmeet⟩ :=
    tripodFirstHit {x | x ∈ P.support} Q hQ P.start_mem_support
  obtain ⟨l, r, hl, hr, eqP⟩ := hP.mem_support_iff_exists_append.mp ht
  subst P
  have hlr (x : V) (hx : x ∈ l.support) (hy : x ∈ r.support) : x = t := by
    by_contra hn
    exact hP.ne_of_mem_support_of_append hn hx hy rfl
  have hbl (x : V) (hx : x ∈ b.support) (hy : x ∈ l.support) : x = t :=
    hmeet x hx (Walk.support_subset_support_append_left l r hy)
  have hbr (x : V) (hx : x ∈ b.support) (hy : x ∈ r.support) : x = t :=
    hmeet x hx (Walk.support_subset_support_append_right l r hy)
  let p : ∀ i, G.Walk t (a i) := Fin.cases l.reverse
    (Fin.cases r (Fin.cases b.reverse (fun i => i.elim0)))
  refine ⟨t, p, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hl.reverse
    · exact hr
    · exact hb.reverse
  · intro i j hij x hx hy
    have e0 : (p 0).support = l.support.reverse := l.support_reverse
    have e1 : (p 1).support = r.support := rfl
    have e2 : (p 2).support = b.support.reverse := b.support_reverse
    fin_cases i <;> fin_cases j <;> simp [e0, e1, e2] at hij hx hy <;>
      first | exact hlr x hx hy | exact hlr x hy hx | exact hbl x hx hy |
        exact hbl x hy hx | exact hbr x hx hy | exact hbr x hy hx


theorem smallStar {W B : Type} [Fintype B] {H : SimpleGraph W}
    (hc : H.Connected) (hb : Fintype.card B ≤ 3) (a : B → W) :
    ∃ t, ∃ p : ∀ i, H.Walk t (a i), (∀ i, (p i).IsPath) ∧
      ∀ i j, i ≠ j → ∀ x, x ∈ (p i).support → x ∈ (p j).support → x = t := by
  classical
  obtain ⟨e⟩ : Nonempty (B ↪ Fin 3) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let b := Function.extend e a (fun _ => hc.nonempty.some)
  have he (i) : b (e i) = a i := e.injective.extend_apply ..
  obtain ⟨t, q, hq, hd⟩ := tripod hc b
  refine ⟨t, fun i => (q (e i)).copy rfl (he i), ?_, ?_⟩
  · intro i
    simpa using hq (e i)
  · intro i j hij x hx hy
    exact hd _ _ (e.injective.ne hij) x (by simpa using hx) (by simpa using hy)

theorem join_support {V : Type} {G : SimpleGraph V} {a b u v : V}
    (p : G.Walk a u) (q : G.Walk b v) (h : G.Adj u v) :
    (p.append (.cons h q.reverse)).support = p.support ++ q.support.reverse := by
  simp [Walk.support_append, Walk.support_reverse]

theorem starTail {V : Type} {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) : a ∉ p.support.tail := by
  have h := hp.support_nodup
  rw [← p.cons_tail_support] at h
  exact (List.nodup_cons.mp h).1

theorem subdivision_of_bags {V : Type} {G : SimpleGraph V} {k : ℕ} (hk : k ≤ 4)
    (B : Fin k → Set V) (hc : ∀ i, (G.induce (B i)).Connected)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (ha : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) :
    ContainsSubdivision (completeGraph (Fin k)) G := by
  classical
  have raw (i j : Fin k) (h : i ≠ j) :
      ∃ u : B i, ∃ v : B j, G.Adj u.val v.val := by
    obtain ⟨u, hu, v, hv, huv⟩ := ha i j h
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, huv⟩
  choose u v huv using raw
  let tip (i j : Fin k) (h : i ≠ j) : B i :=
    if i < j then u i j h else v j i h.symm
  have link (i j : Fin k) (h : i ≠ j) : G.Adj (tip i j h).val (tip j i h.symm).val := by
    rcases lt_or_gt_of_ne h with hl | hl
    · simpa [tip, hl, not_lt.mpr hl.le] using huv i j h
    · simpa [tip, hl, not_lt.mpr hl.le] using (huv j i h.symm).symm
  let N (i : Fin k) := {j : Fin k // i ≠ j}
  have cardN (i : Fin k) : Fintype.card (N i) ≤ 3 := by
    have h := Fintype.card_subtype_lt (p := fun j : Fin k => i ≠ j) (x := i) (by simp)
    rw [Fintype.card_fin] at h
    change Fintype.card {j : Fin k // i ≠ j} ≤ 3
    omega
  choose t q hq hdq using fun i => smallStar (hc i) (cardN i)
    (fun j : N i => tip i j.val j.property)
  let arm (i j : Fin k) (h : i ≠ j) : G.Walk (t i).val (tip i j h).val :=
    (q i ⟨j, h⟩).map (Embedding.induce (B i)).toHom
  have path (i j : Fin k) (h : i ≠ j) : (arm i j h).IsPath :=
    (hq i ⟨j, h⟩).map Subtype.val_injective
  have liftMem (i j : Fin k) (h : i ≠ j) {x : V} (hx : x ∈ (arm i j h).support) :
      ∃ z : B i, z ∈ (q i ⟨j, h⟩).support ∧ z.val = x := by
    change x ∈ ((q i ⟨j, h⟩).map (Embedding.induce (B i)).toHom).support at hx
    rw [Walk.support_map] at hx
    exact List.mem_map.mp hx
  have inside (i j : Fin k) (h : i ≠ j) {x : V} (hx : x ∈ (arm i j h).support) :
      x ∈ B i := by
    obtain ⟨z, _, rfl⟩ := liftMem i j h hx
    exact z.property
  have uniqueBag {i j : Fin k} {x : V} (hx : x ∈ B i) (hy : x ∈ B j) : i = j :=
    by_contra fun h => Set.disjoint_left.mp (hd i j h) hx hy
  have sameArm {i j l : Fin k} (h : i ≠ j) (g : i ≠ l) {x : V}
      (hx : x ∈ (arm i j h).support.tail) (hy : x ∈ (arm i l g).support.tail) : j = l := by
    by_contra hj
    obtain ⟨z, hz, rfl⟩ := liftMem _ _ _ (List.mem_of_mem_tail hx)
    obtain ⟨w, hw, hwz⟩ := liftMem _ _ _ (List.mem_of_mem_tail hy)
    have hwe : w = z := Subtype.ext hwz
    subst w
    have hzt := hdq i ⟨j,h⟩ ⟨l,g⟩ (fun e => hj (congrArg Subtype.val e)) z hz hw
    exact starTail (path _ _ h) (hzt ▸ hx)
  let P (i j : Fin k) (h : i ≠ j) :=
    (arm i j h).append (.cons (link i j h) (arm j i h.symm).reverse)
  have supportP (i j : Fin k) (h : i ≠ j) :
      (P i j h).support = (arm i j h).support ++ (arm j i h.symm).support.reverse :=
    join_support ..
  have inner (i j : Fin k) (h : i ≠ j) {x : V} (hx : x ∈ (P i j h).support.tail.dropLast) :
      x ∈ (arm i j h).support.tail ∨ x ∈ (arm j i h.symm).support.tail := by
    rw [supportP, List.tail_append_of_ne_nil (Walk.support_ne_nil _),
      List.dropLast_append_of_ne_nil, List.dropLast_reverse, List.mem_append,
      List.mem_reverse] at hx
    · exact hx
    · simp
  have avoid {i j l : Fin k} (h : i ≠ j) {x : V}
      (hx : x ∈ (arm i j h).support.tail) (e : (t l).val = x) : False := by
    subst x
    obtain rfl := uniqueBag (inside i j h (List.mem_of_mem_tail hx)) (t l).property
    exact starTail (path _ _ h) hx
  have matchArms {i j l m : Fin k} (h : i ≠ j) (g : l ≠ m) {x : V}
      (hx : x ∈ (arm i j h).support.tail) (hy : x ∈ (arm l m g).support.tail) :
      i = l ∧ j = m := by
    obtain rfl := uniqueBag (inside _ _ _ (List.mem_of_mem_tail hx))
      (inside _ _ _ (List.mem_of_mem_tail hy))
    exact ⟨rfl, sameArm _ _ hx hy⟩
  refine ⟨fun i => (t i).val, fun i j h => P i j h, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro i j e
    change (t i).val = (t j).val at e
    exact uniqueBag (show (t j).val ∈ B i from e ▸ (t i).property) (t j).property
  · intro i j h
    rw [Walk.isPath_def, supportP, List.nodup_append]
    refine ⟨(path _ _ h).support_nodup, List.nodup_reverse.mpr (path _ _ (Ne.symm h)).support_nodup, ?_⟩
    intro x hx y hy e
    subst y
    exact h (uniqueBag (inside _ _ _ hx) (inside _ _ _ (List.mem_reverse.mp hy)))
  · intro i j h x hx ⟨l, e⟩
    rcases inner _ _ h hx with hx | hx <;> exact avoid _ hx e
  · intro i j h l m g hne x hx hy
    apply hne
    rw [Sym2.eq_iff]
    rcases inner _ _ h hx with hx | hx <;> rcases inner _ _ g hy with hy | hy
    · exact Or.inl (matchArms _ _ hx hy)
    · exact Or.inr (matchArms _ _ hx hy)
    · exact Or.inr (matchArms _ _ hx hy).symm
    · exact Or.inl (matchArms _ _ hx hy).symm

section

variable {V : Type*} {G : SimpleGraph V}

def Touch (G : SimpleGraph V) (A B : Set V) : Prop :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

theorem Touch.symm {A B : Set V} (h : Touch G A B) : Touch G B A := by
  obtain ⟨a, ha, b, hb, e⟩ := h
  exact ⟨b, hb, a, ha, e.symm⟩

def Sees (G : SimpleGraph V) (v : V) (A : Set V) : Prop :=
  ∃ a ∈ A, G.Adj v a

def FourBags (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 4 → Set V, (∀ i, (G.induce (f i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) ∧ ∀ i j, i ≠ j → Touch G (f i) (f j)

structure Roots (G : SimpleGraph V) (A B : Set V) : Prop where
  left : (G.induce A).Preconnected
  right : (G.induce B).Preconnected
  separate : Disjoint A B
  link : A.Nonempty → B.Nonempty → Touch G A B

theorem Roots.union {A B : Set V} (r : Roots G A B) :
    (G.induce (A ∪ B)).Preconnected := by
  rcases Set.eq_empty_or_nonempty A with rfl | ha
  · rw [Set.empty_union]
    exact r.right
  rcases Set.eq_empty_or_nonempty B with rfl | hb
  · rw [Set.union_empty]
    exact r.left
  obtain ⟨a, h₁, b, h₂, e⟩ := r.link ha hb
  exact (G.connected_induce_union r.left r.right h₁ h₂ e).preconnected

theorem pathTailSet {U : Set V} {u v : U} (hne : u ≠ v)
    (hr : (G.induce U).Reachable u v) :
    ∃ S ⊆ U, (v : V) ∈ S ∧ (u : V) ∉ S ∧ Sees G u S ∧ (G.induce S).Connected := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  cases p with
  | nil => exact (hne rfl).elim
  | @cons a b c e p =>
    let f := (SimpleGraph.Embedding.induce (G := G) U).toHom
    let q := p.map f
    refine ⟨{x | x ∈ q.support}, ?_, q.end_mem_support, ?_, ?_, q.connected_induce_support⟩
    · intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp (p.support_map f ▸ hx)
      exact w.property
    · intro hx
      obtain ⟨w, hw, he⟩ := List.mem_map.mp (p.support_map f ▸ hx)
      exact (Walk.cons_isPath_iff _ _).mp hp |>.2 (Subtype.ext he ▸ hw)
    · exact ⟨b, q.start_mem_support, e⟩

theorem fourOfPath {A B U : Set V} (r : Roots G A B)
    (hA : Disjoint A U) (hB : Disjoint B U) {u v : U} (hne : u ≠ v)
    (uA : Sees G u A) (uB : Sees G u B) (vA : Sees G v A) (vB : Sees G v B)
    (hr : (G.induce U).Reachable u v) : FourBags G := by
  obtain ⟨S, hS, hv, hu, us, cs⟩ := pathTailSet hne hr
  obtain ⟨a, ha, ea⟩ := uA
  obtain ⟨b, hb, eb⟩ := uB
  obtain ⟨c, hc, ec⟩ := vA
  obtain ⟨d, hd, ed⟩ := vB
  have cA : (G.induce A).Connected := { preconnected := r.left, nonempty := ⟨⟨a, ha⟩⟩ }
  have cB : (G.induce B).Connected := { preconnected := r.right, nonempty := ⟨⟨b, hb⟩⟩ }
  have cU : (G.induce {(u : V)}).Connected :=
    { preconnected := Preconnected.of_subsingleton }
  have dAB := r.separate
  have dAu : Disjoint A {(u : V)} := Set.disjoint_singleton_right.mpr
    (fun h => Set.disjoint_left.mp hA h u.property)
  have dBu : Disjoint B {(u : V)} := Set.disjoint_singleton_right.mpr
    (fun h => Set.disjoint_left.mp hB h u.property)
  have dAS := hA.mono_right hS
  have dBS := hB.mono_right hS
  have duS : Disjoint {(u : V)} S := Set.disjoint_singleton_left.mpr hu
  have tAB := r.link ⟨a, ha⟩ ⟨b, hb⟩
  have tAu : Touch G A {(u : V)} := ⟨a, ha, u, rfl, ea.symm⟩
  have tBu : Touch G B {(u : V)} := ⟨b, hb, u, rfl, eb.symm⟩
  have tAS : Touch G A S := ⟨c, hc, v, hv, ec.symm⟩
  have tBS : Touch G B S := ⟨d, hd, v, hv, ed.symm⟩
  have tuS : Touch G {(u : V)} S := ⟨u, rfl, us⟩
  refine ⟨![A, B, {(u : V)}, S], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> first | exact cA | exact cB | exact cU | exact cs
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | exact Disjoint.symm (by assumption)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | assumption | exact Touch.symm (by assumption)

open Classical in
noncomputable def inside (G : SimpleGraph V) (U : Finset V) (w : V) : ℕ :=
  (U.filter (G.Adj w)).card

open Classical in
noncomputable def flag (p : Prop) : ℕ := if p then 1 else 0

theorem sees_union {A B : Set V} {w : V} :
    Sees G w (A ∪ B) ↔ Sees G w A ∨ Sees G w B := by
  unfold Sees
  constructor
  · rintro ⟨x, ha | hb, e⟩
    · exact Or.inl ⟨x, ha, e⟩
    · exact Or.inr ⟨x, hb, e⟩
  · rintro (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · exact ⟨x, Or.inl hx, e⟩
    · exact ⟨x, Or.inr hx, e⟩

theorem flag_union {A B : Set V} {w : V} (h : ¬(Sees G w A ∧ Sees G w B)) :
    flag (Sees G w (A ∪ B)) = flag (Sees G w A) + flag (Sees G w B) := by
  by_cases ha : Sees G w A <;> by_cases hb : Sees G w B <;> simp_all [flag, sees_union]

open Classical in
theorem inside_erase (U : Finset V) {z : V} (hz : z ∈ U) (w : V) :
    inside G (U.erase z) w + flag (Sees G w {z}) = inside G U w := by
  classical
  have h1 : (U.erase z).filter (G.Adj w) = (U.filter (G.Adj w)).erase z := by
    ext x; simp [and_assoc]
  unfold inside flag Sees
  rw [h1]
  by_cases h : G.Adj w z
  · have hmem : z ∈ U.filter (G.Adj w) := Finset.mem_filter.mpr ⟨hz, h⟩
    have hcard := Finset.card_erase_add_one hmem
    simp only [Set.mem_singleton_iff, exists_eq_left, h, ↓reduceIte]
    omega
  · have hnot : z ∉ U.filter (G.Adj w) := by simp [h]
    rw [Finset.erase_eq_of_notMem hnot]
    simp [h]

open Classical in
theorem erase_nonempty (U : Finset V) {z : V} (hz : z ∈ U) {A B : Set V}
    (h : 3 ≤ inside G U z + flag (Sees G z A) + flag (Sees G z B)) :
    (U.erase z).Nonempty := by
  classical
  by_contra h0
  have he := Finset.not_nonempty_iff_eq_empty.mp h0
  have hu := Finset.insert_erase hz
  rw [he, Finset.insert_empty] at hu
  rw [← hu] at h
  by_cases ha : Sees G z A <;> by_cases hb : Sees G z B <;> simp [inside, flag, Finset.filter_singleton, ha, hb] at h

theorem selectRoot (U : Finset V) (hU : U.Nonempty) (A B : Set V)
    (unique : ∀ u ∈ U, ∀ v ∈ U, Sees G u A ∧ Sees G u B → Sees G v A ∧ Sees G v B → u = v) :
    ∃ z ∈ U, (∀ w ∈ U, w ≠ z → ¬(Sees G w A ∧ Sees G w B)) ∧
      ((∃ w ∈ U, Sees G w (A ∪ B)) → Sees G z (A ∪ B)) := by
  by_cases h : ∃ z ∈ U, Sees G z A ∧ Sees G z B
  · obtain ⟨z, hz, ha, hb⟩ := h
    exact ⟨z, hz, fun w hw hne hboth => hne (unique w hw z hz hboth ⟨ha, hb⟩),
      fun _ => sees_union.mpr (Or.inl ha)⟩
  have hn : ∀ w ∈ U, ¬(Sees G w A ∧ Sees G w B) := fun w hw e => h ⟨w, hw, e⟩
  by_cases h₁ : ∃ w ∈ U, Sees G w (A ∪ B)
  · obtain ⟨z, hz, hz'⟩ := h₁
    exact ⟨z, hz, fun w hw _ => hn w hw, fun _ => hz'⟩
  obtain ⟨z, hz⟩ := hU
  exact ⟨z, hz, fun w hw _ => hn w hw, fun e => (h₁ e).elim⟩

theorem cutComponent (U : Finset V) {u v : (U : Set V)}
    (hn : ¬(G.induce (U : Set V)).Reachable u v) :
    ∃ C ⊆ U, C.Nonempty ∧ C.card < U.card ∧ ∀ w ∈ C, inside G C w = inside G U w := by
  classical
  let R (w : V) := ∃ hw : w ∈ U, (G.induce (U : Set V)).Reachable u ⟨w, hw⟩
  let C := U.filter R
  have sub : C ⊆ U := Finset.filter_subset _ _
  refine ⟨C, sub, ⟨u, Finset.mem_filter.mpr ⟨u.property, u.property, .refl u⟩⟩,
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩), ?_⟩
  · intro eq
    have hv : v.val ∈ C := by rw [eq]; exact v.property
    exact hn ((Finset.mem_filter.mp hv).2.choose_spec)
  · intro w hw
    obtain ⟨hwU, rw'⟩ := (Finset.mem_filter.mp hw).2
    unfold inside
    congr 1
    ext x
    simp only [Finset.mem_filter, C]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨hx, e⟩
      have e' : (G.induce (U : Set V)).Adj ⟨w, hwU⟩ ⟨x, hx⟩ := e
      exact ⟨⟨hx, hx, rw'.trans e'.reachable⟩, e⟩

/-- The ordinary vertices have three neighbors when each root set counts as one vertex. -/
theorem bagsFromRoots (G : SimpleGraph V) (U : Finset V) (hU : U.Nonempty)
    (A B : Set V) (r : Roots G A B) (hA : Disjoint A (U : Set V))
    (hB : Disjoint B (U : Set V))
    (high : ∀ w ∈ U, 3 ≤ inside G U w + flag (Sees G w A) + flag (Sees G w B)) :
    FourBags G := by
  classical
  by_cases pair : ∃ u v : (U : Set V), u ≠ v ∧
      (Sees G u A ∧ Sees G u B) ∧ (Sees G v A ∧ Sees G v B)
  · obtain ⟨u, v, hne, ⟨ua, ub⟩, va, vb⟩ := pair
    by_cases hr : (G.induce (U : Set V)).Reachable u v
    · exact fourOfPath r hA hB hne ua ub va vb hr
    obtain ⟨C, hC, cn, lt, same⟩ := cutComponent U hr
    exact bagsFromRoots G C cn A B r (hA.mono_right hC) (hB.mono_right hC)
      (fun w hw => (same w hw).symm ▸ high w (hC hw))
  have unique : ∀ u ∈ U, ∀ v ∈ U,
      Sees G u A ∧ Sees G u B → Sees G v A ∧ Sees G v B → u = v := by
    intro u hu v hv ua va
    by_contra h
    exact pair ⟨⟨u, hu⟩, ⟨v, hv⟩, fun eq => h (congrArg Subtype.val eq), ua, va⟩
  obtain ⟨z, hz, uniqueZ, prefer⟩ := selectRoot U hU A B unique
  let M := if Sees G z (A ∪ B) then A ∪ B else ∅
  have subM : M ⊆ A ∪ B := by
    dsimp [M]
    split <;> simp
  have dm : Disjoint M (U : Set V) := (Set.disjoint_union_left.mpr ⟨hA, hB⟩).mono_left subM
  have cm : (G.induce M).Preconnected := by
    by_cases h : Sees G z (A ∪ B)
    · rw [show M = A ∪ B by simp [M, h]]
      exact r.union
    · rw [show M = ∅ by simp [M, h]]
      exact Preconnected.of_subsingleton
  have roots : Roots G M {z} := by
    refine ⟨cm, Preconnected.of_subsingleton, Set.disjoint_singleton_right.mpr
      (fun hm => Set.disjoint_left.mp dm hm hz), ?_⟩
    intro hm _
    by_cases h : Sees G z (A ∪ B)
    · obtain ⟨a, ha, e⟩ := h
      exact ⟨a, by simpa [M, show Sees G z (A ∪ B) from ⟨a, ha, e⟩] using ha, z, rfl, e.symm⟩
    · simp [M, h] at hm
  have smaller := Finset.erase_ssubset hz
  refine bagsFromRoots G (U.erase z) (erase_nonempty U hz (high z hz)) M {z} roots
    (dm.mono_right (Finset.erase_subset z U)) ?_ ?_
  · simp
  · intro w hw
    obtain ⟨hwz, hwU⟩ := Finset.mem_erase.mp hw
    have see : Sees G w M ↔ Sees G w (A ∪ B) := by
      by_cases h : Sees G z (A ∪ B)
      · simp [M, h]
      · have hn : ¬Sees G w (A ∪ B) := fun e => h (prefer ⟨w, hwU, e⟩)
        rw [show M = ∅ by simp [M, h]]
        exact ⟨fun ⟨_, ha, _⟩ => ha.elim, fun e => (hn e).elim⟩
    rw [propext see, flag_union (uniqueZ w hwU hwz)]
    have count := inside_erase (G := G) U hz w
    have enough := high w hwU
    omega
termination_by U.card
decreasing_by
  all_goals first | assumption | exact Finset.card_lt_card smaller

end

section

variable {V : Type} (G : SimpleGraph V)

lemma chromatic_core [Fintype V] {d : ℕ} (hc : ¬ G.Colorable d) :
    ∃ s : Set V, s.Nonempty ∧ ∀ v : s, d ≤ Nat.card ((G.induce s).neighborSet v) := by
  classical
  let bad : Set (Set V) := {s | ¬ (G.induce s).Colorable d}
  have hb : Set.univ ∈ bad := by
    intro ⟨c⟩
    exact hc ⟨Coloring.mk (fun v => c ⟨v, Set.mem_univ v⟩) fun {_ _} h => c.valid h⟩
  obtain ⟨s, hs, hmin⟩ := Set.exists_min_image bad (fun s => Nat.card s) (Set.toFinite _) ⟨_, hb⟩
  change ¬ (G.induce s).Colorable d at hs
  refine ⟨s, ?_, fun x => ?_⟩
  · by_contra! h
    subst s
    exact hs ⟨Coloring.mk (fun v => v.2.elim) fun {v} => v.2.elim⟩
  · by_contra! low
    let t := s \ {x.val}
    let inc : t → s := fun v => ⟨v.1, v.2.1⟩
    have hlt : Nat.card t < Nat.card s := by
      simp only [Nat.card_eq_fintype_card]
      apply Fintype.card_lt_of_injective_not_surjective inc
      · exact fun _ _ h => Subtype.ext (congrArg (fun u : s => u.1) h)
      · intro h
        obtain ⟨v, hv⟩ := h x
        exact v.2.2 (congrArg Subtype.val hv)
    have ht : (G.induce t).Colorable d := by
      by_contra ht
      exact hlt.not_ge (hmin t ht)
    obtain ⟨c⟩ := ht
    let others (v : s) (h : v ≠ x) : t := ⟨v.val, v.2, fun e => h (Subtype.ext e)⟩
    let used (v : (G.induce s).neighborSet x) : Fin d :=
      c (others v.val (show (G.induce s).Adj x v.1 from v.2).ne.symm)
    have hns : ¬ Function.Surjective used := by
      intro h
      have := Nat.card_le_card_of_surjective used h
      simp only [Nat.card_fin] at this
      omega
    change ¬ ∀ y, ∃ a, used a = y at hns
    push Not at hns
    obtain ⟨free, hfree⟩ := hns
    refine hs ⟨Coloring.mk (fun v => if h : v = x then free else c (others v h)) ?_⟩
    intro u v huv
    by_cases hu : u = x
    · subst u
      simpa [huv.ne.symm] using (fun e => hfree ⟨v, huv⟩ e.symm : free ≠ used ⟨v, huv⟩)
    by_cases hv : v = x
    · subst v
      simpa [hu] using (hfree ⟨u, huv.symm⟩ : used ⟨u, huv.symm⟩ ≠ free)
    simpa [hu, hv] using (c.valid (show (G.induce t).Adj (others u hu) (others v hv) from huv))

lemma small0 : ContainsSubdivision (completeGraph (Fin 0)) G := by
  exact ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩⟩

lemma cliqueModel {k : ℕ} (f : Fin k → V) (hf : Function.Injective f)
    (ha : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    ContainsSubdivision (completeGraph (Fin k)) G := by
  refine ⟨f, fun i j h => (ha i j h).toWalk, hf, fun _ _ _ => Adj.isPath_toWalk _, ?_, ?_⟩ <;>
    simp [Adj.toWalk]

lemma small1 (h : 1 ≤ G.chromaticNumber) : ContainsSubdivision (completeGraph (Fin 1)) G := by
  cases isEmpty_or_nonempty V with
  | inl hV => simp at h
  | inr hV =>
    obtain ⟨v⟩ := hV
    exact cliqueModel G (fun _ => v) (Function.injective_of_subsingleton _) fun i j hij =>
      (hij (Subsingleton.elim i j)).elim

lemma small2 (h : 2 ≤ G.chromaticNumber) : ContainsSubdivision (completeGraph (Fin 2)) G := by
  obtain ⟨u, v, he⟩ := G.ne_bot_iff_exists_adj.mp (two_le_chromaticNumber_iff_ne_bot.mp h)
  apply cliqueModel G ![u,v]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [he.ne, he.ne.symm]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [he.symm]

end

lemma triangle_bags {V : Type} {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    (s : Set V) (hs : (G.induce s).Connected) (hx : x ∉ s) (hy : y ∉ s)
    (ha : ∃ z ∈ s, G.Adj x z) (hb : ∃ z ∈ s, G.Adj y z) :
    ∃ B : Fin 3 → Set V, (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) := by
  let B : Fin 3 → Set V := ![{x}, {y}, s]
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Connected.of_subsingleton (G := G.induce {x})
    · exact Connected.of_subsingleton (G := G.induce {y})
    · exact hs
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B, hxy.ne, hxy.ne.symm]
  · obtain ⟨a, has, hxa⟩ := ha
    obtain ⟨b, hbs, hyb⟩ := hb
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [B, hxy.symm] <;>
      first | exact ⟨a, has, hxa⟩ | exact ⟨a, has, hxa.symm⟩
            | exact ⟨b, hbs, hyb⟩ | exact ⟨b, hbs, hyb.symm⟩

lemma small3_bags {V : Type} (G : SimpleGraph V) (h : 3 ≤ G.chromaticNumber) :
    ∃ B : Fin 3 → Set V, (∀ i, (G.induce (B i)).Connected) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) := by
  have hna : ¬ G.IsAcyclic := fun ha => by
    have := h.trans (ha.colorable_two.chromaticNumber_le)
    norm_num at this
  unfold IsAcyclic at hna
  push Not at hna
  obtain ⟨x, p, hp⟩ := hna
  have hl := hp.three_le_length
  cases p with
  | nil => simp at hl
  | @cons _ y _ hxy r =>
    cases r with
    | nil => simp at hl
    | @cons _ z _ hyz q =>
      have hpath := (Walk.cons_isCycle_iff (Walk.cons hyz q) hxy).mp hp |>.1
      obtain ⟨hq, hy⟩ := (Walk.cons_isPath_iff hyz q).mp hpath
      have hn : ¬ q.Nil := by
        rw [Walk.not_nil_iff_lt_length]
        simp only [Walk.length_cons] at hl
        omega
      refine triangle_bags hxy {a | a ∈ q.dropLast.support} q.dropLast.connected_induce_support ?_ ?_
        ⟨_, q.dropLast.end_mem_support, (q.adj_penultimate hn).symm⟩
        ⟨_, q.dropLast.start_mem_support, hyz⟩
      · change x ∉ q.dropLast.support
        rw [q.support_dropLast hn]
        intro hm
        simpa using hq.support_nodup.rel_dropLast_getLast hm
      · intro hm
        exact hy (List.dropLast_subset _ (q.support_dropLast hn ▸ hm))

theorem fourFromCore {V : Type} [Fintype V] (G : SimpleGraph V)
    (s : Set V) (hs : s.Nonempty)
    (hdeg : ∀ v : s, 3 ≤ Nat.card ((G.induce s).neighborSet v)) : FourBags G := by
  classical
  have root : Roots G ∅ ∅ :=
    ⟨Preconnected.of_subsingleton, Preconnected.of_subsingleton, by simp, by simp⟩
  have hn : s.toFinset.Nonempty := by
    obtain ⟨z, hz⟩ := hs
    exact ⟨z, Set.mem_toFinset.mpr hz⟩
  apply bagsFromRoots G s.toFinset hn ∅ ∅ root (by simp) (by simp)
  intro w hw
  have wmem := Set.mem_toFinset.mp hw
  let e : ((G.induce s).neighborSet ⟨w, wmem⟩) ≃ ↥(s.toFinset.filter (G.Adj w)) :=
    { toFun := fun z => ⟨z.1.1, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, Set.mem_toFinset.mp (Finset.mem_filter.mp z.2).1⟩,
        (Finset.mem_filter.mp z.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : Nat.card ((G.induce s).neighborSet ⟨w, wmem⟩) = inside G s.toFinset w := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
    rfl
  simpa [flag, Sees] using (hdeg ⟨w, wmem⟩).trans_eq hcard

end HajosDirac
