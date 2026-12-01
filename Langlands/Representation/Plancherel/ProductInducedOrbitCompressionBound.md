# Uniform compression bounds for orbit coefficients

Module `Langlands.Representation.Plancherel.ProductInducedOrbitCompressionBound`,
namespace `Langlands.Plancherel`. It works with the published coherent smooth
orbit sections (`productInducedSmoothOrbitSections`), their full action of
`G × G` (`productInducedSmoothOrbitRepresentation`), and their coefficient map
on the discrete-series orbit (`unitaryOrbitCoefficientMap`).

## Declarations

- `unitaryOrbitRepresentativeCoefficientMap_action`: on the fiber at a
  representative `A`, the coefficient map turns the action of `x ∈ G × G` into
  `g ↦ x.2⁻¹ g x.1`. This is the published `CompactInduction.coefficientMap_action`.
- `sectionEvalFirst he A`: evaluation of a section at `A`, as an intertwiner from
  the first factor of the section representation to the first factor of the
  fiber at `A`. It is literally evaluation, because the section action is
  pointwise (`productInducedSmoothOrbitRepresentation_apply`).
- `exists_unitaryOrbitCoefficient_compression_bound` (main result).

## Main result

Hypotheses:

- `P \ G` is compact, the orbit is compact, and compact open subgroups of `M`
  are cofinal.
- `H ≤ K` is a compact open subgroup, and `b` is an Iwahori contraction for `H`.
- There are `θ < 1` and `c₀ > 0` such that, at every representative `A` of the
  unitary orbit, every eigenvalue of the compression `C_H(b)` on
  `(I_P^G A)^H` and on `(I_P^G Ǎ)^H` has norm at most `c₀ θ`.
- `q` is a section fixed by `H × H`.

Write `C₁` for first-factor compression by `b` on sections. The theorem gives
`B` and `Q ≥ 1` such that, for every orbit point `ω` and every `n`,

`‖coef(C₁^n q)(ω)(b^n)⁻¹‖ ≤ c₀^{2n} · B (1/2)^⌊n/Q⌋ (1/2)^⌊n/Q⌋`.

## Proof

1. Each `I_P^G A` and `I_P^G Ǎ` is admissible (`normalizedInductionFunctor_obj_isAdmissible`
   and `SmoothRep.isAdmissible_contragredient_iff`). So the `H × H`-fixed vectors
   of every fiber are finite-dimensional, by
   `finiteDimensional_fixedVectors_of_tensorEquiv` applied to the published
   `normalizedProductInductionTensorEquiv`.
2. Let `D` be the dimension of the fixed vectors of `H × H` in the compact
   picture of `π`. Then `finrank_fixedVectors_fiber_le` bounds every fiber's
   dimension by `D`. The decay constant `Q` comes from
   `exists_coefficient_inl_pow_decay D`.
3. Window bound. For each of the finitely many pairs `j, k < Q (D + 1)`, the
   function `ω ↦ ‖coef(C₁^j q)(ω)(b^k)⁻¹‖` is continuous
   (`continuous_unitaryOrbitCoefficient`). It is therefore bounded on the compact
   orbit, by some `B_{jk}`. The constant is `M' = Σ_{j,k} |B_{jk}| / c₀^{j+k}`
   and `B = 4^D M'`.
4. At an orbit point, choose a representative `A`
   (`unitaryOrbitRepresentativeDiscreteSeriesOrbit_surjective`). The coefficient is
   the fiber coefficient of the value at `A`
   (`unitaryOrbitCoefficientMap_representative`). Section compression goes to
   fiber compression under `sectionEvalFirst` (`compressedAction_pow_natural_map`).
   The value of `q` at `A` is `H × H`-fixed. The fiber estimate
   `exists_coefficient_inl_pow_decay` then gives the bound.

## Provenance

Internal. This is the uniform form, over the whole compact orbit, of the
spectral estimate that replaces the uniform positive-part estimate (4) in the
proof of Waldspurger (2003), VI.4.1, printed pp. 307–309.
