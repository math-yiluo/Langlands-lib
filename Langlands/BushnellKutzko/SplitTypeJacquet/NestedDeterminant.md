# Residue determinants on nested simple-stratum groups

Module `Langlands.BushnellKutzko.SplitTypeJacquet.NestedDeterminant`. The predicate
`IsSimpleJResidueDeterminant` of the module `ResidueDeterminant` says that a homomorphism on
`J(β, 𝔄)` is trivial on `J¹(β, 𝔄)` and, on `U(𝔅)`, is the residue of the `E`-linear
determinant up to a fixed isomorphism of the unit group of the residue field of `E = F[β]`.

- `maximalJReduction_isResidueDeterminant`: let `M` be a simple stratum of second index zero,
  `E = elementAlgebra M.b`, and suppose the relative chain of `M` has period one. For every
  lattice chain `L` over `𝒪[E]` with the same zeroth lattice, bases of its layers and an
  ordering of the basis vectors, the determinant of `maximalJReduction` satisfies
  `IsSimpleJResidueDeterminant M`. Triviality on `J¹` is `maximalJReduction_ker`. The value
  on `U(𝔅_M)` is `maximalJReduction_det`, with unit isomorphism induced by `residueEquivE`.
- `fineDeterminant_isResidueDeterminant`: let `M` and `S` be simple strata of second index
  zero with the same element, both normalized by `Eˣ`, with `U(𝔄_S) ≤ U(𝔄_M)`,
  `U¹(𝔄_M) ≤ U¹(𝔄_S)`, the relative chain of `M` of period one and with the zeroth lattice of
  the relative chain of `S`. If the determinant of `maximalJReduction` satisfies
  `IsSimpleJResidueDeterminant M`, then the restriction of `fineDeterminant` to `J(β, 𝔄_S)`
  satisfies `IsSimpleJResidueDeterminant S`. It is trivial on `J¹(β, 𝔄_S) ≤ U¹(𝔄_S)` by
  `fineDeterminant_apply_congruence`. On `U(𝔅_S) ≤ U(𝔅_M)` it equals the determinant of
  `maximalJReduction` by `fineDeterminant_comp_fineParabolic`, and the hypothesis restricts
  along this inclusion (`IsRelativeResidueDeterminant.comp_inclusion`,
  `comp_parameterCongr`).

The two statements give, on the groups of a maximal and of a finer simple stratum, the same
determinant character with the same identification of residue units. Characters of the form
`χ ∘ det` are the twists relating `β`-extensions in C. J. Bushnell and P. C. Kutzko, *The
admissible dual of GL(N) via compact open subgroups* (1993), (5.2.2)(ii), printed p. 166 (PDF
p. 178). The statements here are derived from the matrix description of the reductions.
