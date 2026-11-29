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
public import HajosDirac.Proof

@[expose] public section

open SimpleGraph HajosDirac

namespace HajosConjecture

/--
**The cases $k \le 4$ (Dirac 1952).**

Every graph with chromatic number at least $4$ contains a subdivision of $K_4$; the cases
$k \le 3$ are elementary.
-/
theorem hajos_conjecture.variants.le_four
    {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (hk : k ≤ 4)
    (h : (k : ℕ∞) ≤ G.chromaticNumber) : ContainsSubdivision (completeGraph (Fin k)) G := by
  interval_cases k
  · exact small0 G
  · exact small1 G h
  · exact small2 G h
  · obtain ⟨B, hc, hd, ha⟩ := small3_bags G h
    exact subdivision_of_bags (by decide) B hc hd ha
  · have hnc : ¬ G.Colorable 3 := by
      intro c
      have hn := h.trans c.chromaticNumber_le
      norm_num at hn
    obtain ⟨s, hs, hdeg⟩ := chromatic_core G hnc
    obtain ⟨B, hc, hd, ha⟩ := fourFromCore G s hs hdeg
    exact subdivision_of_bags (by decide) B hc hd ha

end HajosConjecture
