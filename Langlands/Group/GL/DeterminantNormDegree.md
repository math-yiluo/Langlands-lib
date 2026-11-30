# The degree of the determinant over a discretely normed field

Module `Langlands.Group.GL.DeterminantNormDegree`, namespace `Langlands.GeneralLinear`. The setting:

- `K` is a normed field whose nonzero norms are `‖x‖ = q^{-ord x}` for some `q > 1` and some
  `ord : K → ℤ`;
- `R` is a commutative ring and `e : R ≃+* K`.

## Order and norm

- `zpow_eq_of_abs_sub_lt`: if `|q^k - q^{k₀}| < q^{k₀} (1 - q⁻¹)`, then `k = k₀`. The proof
  compares with `q^{k₀ ± 1}`.
- `ord_eq_of_norm_eq`, `ord_mul`: the order is determined by the norm, and it is additive. This
  follows from injectivity of `k ↦ q^k`.
- `eventually_norm_eq`: the norm is locally constant on `K^×`. Near `x ≠ 0` the norm is closer to
  `‖x‖` than `‖x‖ (1 - q⁻¹)`, so by `zpow_eq_of_abs_sub_lt` it equals `‖x‖`.

## The degree

- `detDegree ord e g = ord (e (det g))` for `g ∈ GL_n(R)`.
- `norm_det_eq_zpow`: `‖e (det g)‖ = q^{-detDegree g}`.
- `detDegree_mul`, `detDegree_one`: the degree is additive.
- `detDegree_scalar`: the scalar matrix `a` has degree `n · ord (e a)`.
- `detDegree_map`: entrywise application of a ring endomorphism `θ` with `‖e (θ a)‖ = ‖e a‖`
  preserves the degree, by `Matrix.GeneralLinearGroup.map_det`.
- `isLocallyConstant_detDegree`: if `e` is continuous, the degree is locally constant on `GL_n(R)`.
  The map `g ↦ e (det g)` is continuous, by `Units.continuous_val.matrix_det`.

## Central elements

- `scalar_injective`, `centralScalar`, `scalar_centralScalar`, `centralScalar_scalar`: for `n > 0`,
  every central element of `GL_n(R)` is the scalar matrix of a unique unit. This is Mathlib's
  `Matrix.GeneralLinearGroup.center_eq_range_scalar`. `centralScalar` is the resulting homomorphism
  `Z(GL_n(R)) → R^×`.
- `detDegree_central`: a central element has degree `n · ord (e (centralScalar z))`.
- `centralOfUnit e x` is the scalar matrix of `e⁻¹ x`, as a central element.
  `continuous_centralOfUnit` shows it is continuous when `e⁻¹` is.
- `isCompact_detDegree_eq_zero`: let the norm-one units of `K` be compact and `e⁻¹` continuous. Then
  the central elements of degree zero form a compact set, namely the image of the norm-one units
  under `centralOfUnit`.

## Provenance

These internal lemmas give elementary properties of the determinant valuation on `GL_n` of a
nonarchimedean local field, read on a ring isomorphic to it. They are used to slice test functions
in the central-character reduction
(`Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction`).
