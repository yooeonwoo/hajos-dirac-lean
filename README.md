# Dirac's Theorem on $K_4$ Subdivisions (Hajós' Conjecture for $k \le 4$) in Lean 4

Standalone Lean 4 (`v4.35.0-rc2`) formalization of Dirac's theorem (1952) and the elementary cases $k \le 3$, matching `HajosConjecture.hajos_conjecture.variants.le_four` from `google-deepmind/formal-conjectures`: every finite simple graph with chromatic number at least $k \le 4$ contains a subdivision of $K_k$.

## Proof Overview

- For $k \le 3$: elementary cases (empty graph, nonempty vertex, single edge, odd cycle via `small3_bags`).
- For $k = 4$: take a smallest induced subgraph that is not 3-colorable (`chromatic_core`), where every vertex has degree at least $3$; maintain two disjoint connected root sets and induct to construct four pairwise adjacent connected branch sets (`fourFromCore`); finally join the three inter-bag edges inside each branch set via a tripod (`tripod`, `subdivision_of_bags`) to obtain a $K_4$-subdivision.

## References

- Gabriel Andrew Dirac (1952), *A property of 4-chromatic graphs and some remarks on critical graphs*, J. London Math. Soc. s1-27, 85–92, DOI: `10.1112/jlms/s1-27.1.85`.
- Statement source: `google-deepmind/formal-conjectures`, `FormalConjectures/Wikipedia/HajosConjecture.lean`.
