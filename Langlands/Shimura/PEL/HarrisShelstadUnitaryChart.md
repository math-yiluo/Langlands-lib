# The multiplier-one Harris group as a product of unitary groups

Let `G` be the group of real points of the Harris similitude group defined by the central simple unitary data `D` and the signature charts `C`, let `G₁ = normOne σ` be its norm-one slice, and let `U = normOneUnitary σ ⊆ G₁` be the multiplier-one subgroup. Write `harrisSignature n d` for the signature function `τ ↦ n - 1` at the distinguished real place `d = C.distinguished` and `τ ↦ n` at the other real places of `E`. The module identifies `U` with the product `productUnitaryGroup I n p = ∏_τ U(p_τ, n - p_τ)` of the module `Langlands.Representation.RealReductive.UnitaryCartan`, with `I` the real places of `E` and `p = harrisSignature n d`. It then translates between the two groups the notions used in stable orbital integrals: regular and elliptic points, stable and ordinary conjugacy, and test functions.

## Main results

- `D.harrisNormOneGroupChart C` identifies `U` with `productUnitaryGroup I n p` through the factorwise signature adjoint.
- `unitaryMatrices_harrisUnitaryChart` (by `rfl`) and `pointMatrices_harrisUnitaryChart_symm`: the chart takes a point to its family of matrices `pointMatrices` at the real places.
- `multiplier_normOneUnitary`: points of `U` have multiplier one.
- `isRegularPoint_harrisUnitaryChart_iff`, `isEllipticPoint_harrisUnitaryChart_iff`: a point of `U` is regular semisimple, respectively elliptic, in the Harris sense (`IsRegularSemisimple`, `IsElliptic`) exactly when its image is a regular, respectively elliptic, point of the product of unitary groups (`IsRegularPoint`, `IsEllipticPoint`).
- `isStablyConjugate_harrisUnitaryChart_iff`: two points of `U` are stably conjugate in the Harris group (`IsStablyConjugate D`) exactly when their images are stably conjugate in the product of unitary groups, i.e. conjugate in `∏_τ GL_n(ℂ)`.
- `isConj_harrisUnitaryChart_iff`: two points of `U` are conjugate in `U` exactly when their images are conjugate in the product of unitary groups.
- `isTestFunction_harrisUnitaryChart`: for a Harris test function `f` and a point `γ ∈ G`, the function `x ↦ orbitalTest D γ f (chart⁻¹ x)` on the product of unitary groups satisfies `IsTestFunction`. It is compactly supported and is the restriction of a smooth function on `∏_τ M_n(ℂ)`.

## Supporting results

- `isConj_piUnits_iff`: two units of a product of monoids are conjugate exactly when their components are conjugate.
- `harrisSignature`: the signature function `τ ↦ if τ = d then n - 1 else n`.
- `pointMatrixUnitAt_harrisUnitaryChart`: the unit matrix of a point of `U` at a place `τ` is the `τ`-component of its image.
- `isSmoothOnNormOne_restrict`: the restriction of a smooth function on `G` to the norm-one slice is smooth there in the sense of `IsSmoothOnNormOne`.

## Proofs

Regularity is the same condition on both sides, so the regular-point equivalence holds by `Iff.rfl`. For ellipticity, a point of `U` has multiplier one, and `|z|² = 1` is equivalent to `|z| = 1`. Stable conjugacy in the product of unitary groups is conjugacy in `(∏_τ M_n(ℂ))ˣ`, which is placewise conjugacy by `isConj_piUnits_iff`. The Library's `isStablyConjugate_of_placewise_isConj` and `isConj_pointMatrixUnitAt_of_isStablyConjugate` show that, for points of equal multiplier, placewise conjugacy of the unit matrices is Harris stable conjugacy. Conjugacy in `U` is carried by the group isomorphism `harrisNormOneGroupChart`.

For test functions, `orbitalTest D γ f` on `G₁` is a constant multiple of the restriction of `f` (`orbitalTest_eq_scale_smul`). The composite of the chart's inverse with the inclusion `U → G₁` is a closed embedding, because `U` is an open and hence closed subgroup, so compact support pulls back. The Library's `normOneSmoothCompactExtension` extends the restriction of `f` to `G₁` to a smooth function on the real vector space `ℝ ⊗_ℚ A`. Read through the linear isomorphism `ℝ ⊗_ℚ A ≅ ∏_τ M_n(ℂ)` given by `realMatrixEquiv`, this extension gives the required smooth function on `∏_τ M_n(ℂ)`.
