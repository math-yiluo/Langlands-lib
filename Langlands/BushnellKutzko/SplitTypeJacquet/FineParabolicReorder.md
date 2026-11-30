# Reordering parabolic intertwiners in a common maximal quotient

Module `Langlands.BushnellKutzko.SplitTypeJacquet.FineParabolicReorder`. Notation as in
`MaximalJQuotient`, `FineParabolicQuotient` and `FineTypeInflation`, for `V = F^n`.

`M` is a simple stratum of second index zero in `End_F(F^n)`, normalized by `Eˣ`, whose
relative chain has period one; `J = J(β, 𝔄_M)` and `J¹ = J¹(β, 𝔄_M)`. `A` and `A'` are two
lattice chains normalized by `Eˣ`, with `U(𝔄) ≤ U(𝔄_M)` and `U(𝔄') ≤ U(𝔄_M)`, whose relative
chains have the zeroth lattice of the relative chain of `M`. `a` and `a'` are cuspidal layer
data on the relative chains of `A` and `A'`, with finite Harish-Chandra data `D` and `D'`
(`layerDatumV`). Write `P_A = U(𝔅_A) J¹` and `ξ_A` for `parabolicRep D` composed with
`fineParabolicReduction`, and similarly `P_{A'}` and `ξ_{A'}`.

- `exists_fineParabolicIntertwiner_of_labels_eq`: suppose `D.labels = D'.labels`, the
  multisets of cuspidal labels. Let `κ` be a smooth finite-dimensional representation of `J`
  and `π` an admissible representation of `Aut_F(F^n)`. If
  `Hom_{P_A}(κ|_{P_A} ⊗ ξ_A, π) ≠ 0`, then `Hom_{P_{A'}}(κ|_{P_{A'}} ⊗ ξ_{A'}, π) ≠ 0`.

Proof. `maximalJReduction` in the coordinates of `A` is a surjection `J → GL_{m+1}(𝓀[E])`
with open kernel `J¹` (`maximalJReduction_surjective`, `maximalJReduction_ker`). The
restriction of `π` to the open compact subgroup `J` is admissible, so
`finite_multiplicitySpace_of_isAdmissible` shows that the multiplicity space
`Hom_{J¹}(κ|_{J¹}, π|_{J¹})` of the module `MultiplicitySpace` (intertwiners on the kernel
`J¹`, not on all of `J`) is finite-dimensional. The action `g · T = π(g) T κ(g⁻¹)` of `J` on it
is trivial on `J¹` and descends through `maximalJReduction` to a representation of
`GL_{m+1}(𝓀[E])` (`multiplicityRep`). The groups `P_A` and `P_{A'}` contain
`J¹` and map onto the standard parabolic subgroups of the shapes of `D` and `D'`
(`fineParabolicReduction_surjective`); for `A'` the reduction in its own coordinates differs
from the one for `A` by conjugation with a fixed element (`maximalJReduction_conjugate`). The
statement is then `exists_tprodIntertwiner_of_labels_eq` of the module
`ParabolicMultiplicity`, which rests on the equality of the dimensions of the two parabolic
Hom spaces for Harish-Chandra data with equal label multisets.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993). (8.3.4), printed p. 291 (PDF p. 303), states that a representation containing a split
type contains each of its associates, the types whose maximal simple factors are a permutation
of the original ones. The book proves it on printed p. 297 (PDF p. 309) by adjacent
transpositions through an intermediate hereditary order and (8.3.5). This module instead
treats an arbitrary rearrangement in one step, inside the finite group
`U(𝔅_M)/U¹(𝔅_M) = GL(R, k_E)` of a maximal order `𝔅_M ⊇ 𝔅` (printed p. 292, PDF p. 304), where
the two layer tensors are cuspidal data on two parabolic subgroups with the same Levi labels.
This finite multiplicity argument is internal to the Library.
