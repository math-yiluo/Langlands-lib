# Finiteness of Satake coefficients and multiplier twists in the chart products

The module `Langlands.BaseChange.Unitary.SimilitudeChartSatakeTwist` proves analytic facts about
the product Satake transform `SimilitudeChartDatum.satakeTransform₀` of a
`SimilitudeChartDatum`. These facts are needed to twist a spherical function on the product of
the base similitude groups by a character of its multiplier:

- a test function has nonzero Satake coefficients on only finitely many classes of the product
  torus modulo its level;
- the Satake coefficients of a bi-invariant test function against an unramified character are
  integrable;
- the Satake transform of `x ↦ F x (ω (ν₀ x) - 1)` is a difference of two Satake transforms
  of `F`.

Kottwitz 1986 §4 (pp. 249–250) and Clozel 1990 §6.1 (printed pp. 282–285) describe the
Hecke algebras of the similitude groups with constrained multiplier inside the Hecke algebras of
the products, through the Satake transform. Characters of the multiplier group act on both
sides, and these facts express that action in the Lean definitions. The finiteness is the
uniqueness of the torus component in the Iwasawa decomposition `g = t u k`, applied to the
finitely many left cosets of the level that cover a compact support.

## Coset sums

- `integrable_of_quotient`: let `U` be an open subgroup of volume one for a left invariant
  measure `μ`, with countably many left cosets. A complex function constant on the left cosets
  of `U` is integrable when its values on the cosets are summable. The proof covers the group
  by the cosets, each of volume one.

## Similitude models

- `SimilitudeModel.linearMatrix_mul_mul_apply_diag`: for `u, u'` in the unitriangular radical
  `N` and `t` in the diagonal torus `T`, the matrices of `u t u'` and of `t` have the same
  diagonal entries. Upper triangular matrices multiply diagonally on the diagonal.
- `SimilitudeModel.mem_K_of_mul_mem_K`: if `u t u'` lies in the hyperspecial level, with `u, u'`
  in `N` and `t` in `T`, then `t` lies in the hyperspecial level. The diagonal entries of `t`
  and of `t⁻¹` are those of `u t u'` and of its inverse `u'⁻¹ t⁻¹ u⁻¹`, so they are integral.

## Chart data

- `SimilitudeChartDatum.torusι₀_mem_K₀_of_mul_mem` and `torusι₀_inv_mul_mem_K₀_of_mem`: the
  product version. If `ι₀ t ρ₀ u` and `ι₀ t' ρ₀ u'` lie in the same left coset `x K₀` of the
  product level, then `ι₀ (t⁻¹ t')` lies in `K₀`.
- `SimilitudeChartDatum.finite_satakeCoefficient₀_ne_zero D F`: for a test function `F` on the
  product `P₀`, the classes of `T₀` modulo `K₀.comap ι₀` that contain a point with nonzero
  Satake coefficient form a finite set. A nonzero coefficient at `t` gives a point `ι₀ t ρ₀ u`
  in the support of `F`. The compact support is covered by finitely many cosets `x K₀`, and
  each coset meets at most one class by the previous item.
- `SimilitudeChartDatum.integrable_satakeCoefficient₀_mul D hF ψ hψ`: for `F` bi-invariant
  under `K₀` and a character `ψ` of `T₀` trivial on `K₀.comap ι₀`, the function
  `t ↦ satakeCoefficient₀ F t * ψ t` is integrable for the product of the torus Haar measures.
  The function is constant on the classes modulo the torus level
  (`satakeCoefficient₀_mul_of_mem_K`) and nonzero on finitely many of them.
- `SimilitudeChartDatum.multiplierTwist D ω F` (definition): the function
  `x ↦ F x * (ω (ν₀ x) - 1)` on `P₀`, for a character `ω` of the multiplier group `A₀`.
  `multiplierTwistTest D ω hω F` is the same function as a test function, when `F` is a test
  function and `ω ∘ ν₀` is trivial on `K₀` (`multiplierTwist_mem`). Then `ω ∘ ν₀` is constant on
  the open cosets `x K₀`, hence locally constant.
- `SimilitudeChartDatum.multiplierTwistTest_mem_biInvariant`: the twist of a bi-`K₀`-invariant
  test function is bi-`K₀`-invariant.
- `SimilitudeChartDatum.satakeCoefficient₀_multiplierTwist`: the Satake coefficient of the
  twist at `t` is `(ω (ν₀ (ι₀ t)) - 1)` times the Satake coefficient of `F`, because the radical
  has multiplier one (`ν₀_radicalι₀`).
- `SimilitudeChartDatum.satakeTransform₀_multiplierTwist`: for `F` bi-`K₀`-invariant and `χ`
  an unramified character of `T₀`,
  `satakeTransform₀ (multiplierTwist ω F) χ =
    satakeTransform₀ F (χ * ω ∘ ν₀ ∘ ι₀) - satakeTransform₀ F χ`.
  Both integrals on the right converge by the integrability statement above.
