# The compact Lie algebra action on the compact source of the Harris cochains

Module `Langlands.Shimura.PEL.HarrisPacketSummandCochainSourceLie`, namespace
`Langlands.Shimura.KottwitzReal`.

The compact source of the Harris cochains in degree `q` is the representation
`harrisPacketSummandCochainSource D C coeff q` of the compact group `K_c` of the unitary pair on
`Λ^q(𝔲/𝔨) ⊗ ξ^∨`. This module works with a coordinate model of it, in which the exterior factor
`Λ^q(𝔲/𝔨)` is replaced by `ℂ^k` through a basis (`harrisCochainExteriorDim C q` is `k`, the
dimension of `Λ^q(𝔲/𝔨)`). In the model the endomorphism algebra of the tensor product is
available as a Lie algebra, and the module equips the model with an action of the compact Lie
algebra `𝔨` and proves the facts used in the highest weight comparison.

## The model

- `harrisCochainExteriorEquiv C q`: the coordinates `Λ^q(𝔲/𝔨) ≃ ℂ^k`;
  `harrisCochainExteriorModelAction C q`: the transported exterior tangent action;
  `harrisCochainExteriorModelLie C q`: the transported derivation action of `𝔨`.
- `harrisPacketSummandCochainSourceModel D C coeff q`: the model action on `ℂ^k ⊗ ξ^∨`;
  `harrisPacketSummandCochainSourceModelLie D C coeff q`: the action of `𝔨` on it (the exterior
  action tensored with the contragredient of the coefficient Lie action, through
  `harrisPacketUnitaryPairInclusion`).
- `harrisPacketSummandCochainSourceModelEquiv D C q` and `..._apply`: the identification
  `Λ^q(𝔲/𝔨) ⊗ ξ^∨ ≃ ℂ^k ⊗ ξ^∨`, which intertwines the compact group actions.
- `exists_harrisPacketSummandCochainSource_equiv_model`: every subrepresentation of the model is
  equivalent to a subrepresentation of the compact source (its preimage).

## Differentials and semisimplicity

- `hasDerivAt_harrisPacketSummandCochainSourceModel` (and the reformulation `..._Model'`): the
  model action differentiates to the `𝔨`-action along tangent curves. The coefficient factor uses
  the derivative of the coefficients along the inverse curve
  (`harrisUnitaryStabilizerPair_isTangent_inv` and the coefficient derivative of
  `HarrisPacketSummandUnitaryCochains`).
- `isSemisimple_harrisPacketSummandCochainSourceModel`: the model is semisimple, its matrix
  coefficients being continuous on the compact group.

## Circle weights

- `harrisPacketSummandCochainSourceModel_diagonalCircle`: the diagonal circle of exponents `c` acts
  through the circle of the distinguished exponents on the exterior factor and the coefficient
  circle on the dual factor.
- `harrisPacketSummandCochainSourceModel_topWeight`: for `c` injective at every factor and a dual
  coefficient circle whose weight `l` space is the line of `v ≠ 0` with no larger weights, the model
  in degree `n − 1` has a one-dimensional weight space at the top tangent weight plus `l`, and no
  larger weights (as in `finrank_harrisPacketSummandCochainSourceCircle_topWeight`).
- `exists_harrisPacketSummandCochainSourceModel_vector`: the wedge of the positive noncompact root
  spaces tensored with a highest weight vector `v` of `ξ^∨` gives a nonzero vector of the model
  whose weight for every diagonal circle is the sum of the two weights.
- `harrisCompactGrading_indicator`, `sum_mul_harrisIndicator`: the diagonal unit `E_aa` at `i` is
  the grading by the indicator of `(i, a)`.
- `isHarrisCompactHighest_harrisPacketSummandCochainSourceModel`: a vector of the model that has
  the weight `μ₀` for every diagonal circle, in a model without weights above `∑ μ₀ c` for `c`, is
  a highest weight vector of weight `μ₀` for `𝔨`. Diagonal elements act by the circle weights
  (`hasCircleDifferential_harrisCompactDiagonalCircle`); a positive root vector raises the
  `c`-weight above the top, where the model has no vectors.
