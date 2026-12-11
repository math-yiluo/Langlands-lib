# Linearity of the regular orbital integrals of a coefficient plus tests

Let `γ` be a regular semisimple point of the Harris group `G = D.rationalInvolution.Points ℝ`,
with normalized point `normalized σ γ` in the norm-one group `G₁` and compatible orbital
measures `O`. Let `b(g) = d ⟪x, P₀(g⁻¹) x⟫` be the normalized inverse coefficient of a
discrete series `P₀` with central character `χ⁻¹`, and let `f` run through Harris test
functions. The module proves that the orbital integral on the zero group `⁰G` of
`harrisSimilitude D C` of the combination `∑ a_f f + t b`, for the pushed-forward measures
`harrisOrbitalMeasureData D C O`, equals `t O(b) + ∑ a_f O(f)`. Here `O(·)` is the
ordinary orbital integral at `normalized σ γ` for the quotient measure `O.quotient`.
The orbital integrals are Bochner integrals, so linearity needs each orbit function to
be integrable on the centralizer quotient; the module proves this first.

## Declarations

- `isRegularSemisimple_isElliptic_normalized_inv`: if `γ` is regular semisimple and
  elliptic, so is the inverse of its normalized point. Ellipticity makes the multiplier
  of `γ` positive, so the normalized point has multiplier one. The characteristic roots
  of the inverse are the inverses of the roots of the normalized point, which are the
  roots of `γ` scaled by `(scale σ γ)⁻¹`. Inversion and nonzero scaling preserve distinct
  roots. Ellipticity asks that every root have squared norm equal to the multiplier; for
  the normalized point both sides are one (`normSq_root_normalized_of_isElliptic`), and
  inversion keeps both sides equal to one.
- `twistedOrbitFunction_id_const_smul`: the ordinary orbit function of `s • f` is
  `s •` the orbit function of `f`, by evaluation on cosets.
- `integrable_twistedOrbitFunction_harrisTest`: on a semisimple normalized orbit the orbit
  function of the restriction `g ↦ f(g)` of a test to `G₁` is integrable. The Library
  theorem `integrable_orbitalTest_of_isSemisimple` gives integrability for the test
  translated by the scalar point of `γ`. By `orbitalTest_eq_scale_smul` that translate
  is the restriction multiplied by the unit `χ(scalarCentral (scale σ γ))`, which
  can be divided out.
- `integrable_twistedOrbitFunction_harrisCoefficient`: the orbit function of `b` is
  integrable at every regular semisimple point. At a non-elliptic point this is the first
  conclusion of `harrisNormOneCoefficientNonEllipticVanishing`. At an elliptic point,
  `harrisNormOneCoefficientEllipticConvergence` gives integrability over `G₁` of
  `x ↦ b(x⁻¹ y⁻¹ x)` at `y = (normalized σ γ)⁻¹`, a regular elliptic point by the first
  declaration. `harrisRegularEllipticConjugacyAverage`, applied to the continuous
  function `b`, turns integrability over the group into integrability on the quotient.
- `orbitalIntegralOn_harrisCoefficient_add_tests`: the linearity identity.
  `orbitalIntegralOn_harrisOrbitalMeasureData` moves the orbital integral on `⁰G` to the
  normalized Harris orbital integral of the same function restricted to `G₁`. On each coset
  the orbit function of `∑ a_f f + t b` is `∑ a_f O_f + t O_b`, with `O_f` and `O_b`
  the orbit functions of the pieces. The integral then splits by `integral_add`,
  `integral_finsetSum` and `integral_const_mul`, using the two integrability results.
