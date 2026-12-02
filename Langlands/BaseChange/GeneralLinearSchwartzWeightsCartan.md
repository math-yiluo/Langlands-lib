# The minor weight and the height on Cartan cells of `GL_n`

Lean module: `Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan`, namespace
`Langlands.BaseChange`. The module proves two properties of the weight `minorSphericalWeight F n`
and the height `matrixHeight F n` of `Langlands.BaseChange.GeneralLinearSchwartzWeights`, which
are what a Cartan decomposition needs:

1. both are bi-invariant under the integral matrices `GL_n(𝒪)`;
2. at a diagonal matrix `diag(a_1, …, a_n)` with `|a_1| ≤ ⋯ ≤ |a_n|` the square of the weight is
   at least `∏_{i<j} |a_i| / |a_j|`, the modulus of the upper triangular Borel subgroup at that
   matrix.

## Setting

`F` is a field with `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]` and
`|·|` is `LocalField.residueNormalizedAbsoluteValue F`. The integral matrices are

`integralGL F n = Langlands.GeneralLinear.Iwasawa.integralRange (ValuativeRel.valuation F) n`,

the image in `GeneralLinear n F` of the invertible matrices over the valuation integers, that is
`GL_n(𝒪)` (module `Langlands.Representation.Whittaker.Iwasawa`);
`GeneralLinear.Cartan.entry_mem_of_mem` gives the integrality of the entries.

## Bi-invariance under `GL_n(𝒪)`

- `residueNormalizedAbsoluteValue_le_one_of_mem_integer`: `|x| ≤ 1` for `x` in the valuation
  integers. The membership is `x ≤ᵥ 1`, and `LocalField.residueNormalizedAbsoluteValue_le_of_vle`
  turns it into `|x| ≤ |1| = 1`.
- `abs_det_le_one`: a square matrix with entries of absolute value at most `1` has determinant of
  absolute value at most `1`. The Leibniz formula `Matrix.det_apply` writes the determinant as a
  signed sum of products of entries, and the ultrametric bound
  `residueNormalizedAbsoluteValue_sum_le` applies.
- `minorNorm_le_one`: the same bound for every minor, hence for `minorNorm F n d A`.
- `abs_entry_le_one`, `abs_det_integralGL`: for `k ∈ integralGL F n` every entry has absolute
  value at most `1`, and `|det k| = 1`, since `|det k| ≤ 1`, `|det k⁻¹| ≤ 1` and
  `|det k| · |det k⁻¹| = 1`.
- `minorNorm_integral_mul`, `minorNorm_mul_integral`: `minorNorm F n d (k A) = minorNorm F n d A`
  and `minorNorm F n d (A k) = minorNorm F n d A` for `k ∈ integralGL F n`. One inequality is
  `minorNorm_mul_le` with `minorNorm F n d k ≤ 1`; the other is the same inequality applied to
  `A = k⁻¹ (k A)` (respectively `A = (A k) k⁻¹`).
- `entryNorm_integral_mul`, `entryNorm_mul_integral`: the same invariance of `entryNorm F n`,
  from the ultrametric bound on the entries `∑_l k_{il} A_{lj}` of a product.
- `minorSphericalWeight_integral_mul_mul`: `minorSphericalWeight F n (k₁ y k₂) =
  minorSphericalWeight F n y` for `k₁, k₂ ∈ integralGL F n`, factor by factor in the product
  defining the weight.
- `matrixHeight_integral_mul_mul`: `matrixHeight F n (k₁ y k₂) = matrixHeight F n y`, using
  `(k₁ y k₂)⁻¹ = k₂⁻¹ y⁻¹ k₁⁻¹`.

## The weight at a diagonal matrix

Write `T_d = {i ∈ Fin n : n - d ≤ i}` for the set of the last `d` indices.

- `prod_le_prod_top`: for a nonnegative monotone `f : Fin n → ℝ` and a `d`-element subset `s`,
  `∏_{i ∈ s} f i ≤ ∏_{i ∈ T_d} f i`. The proof splits both products over `s ∩ T_d`; the
  remaining factors are bounded by `f` at the index `n - d`, from above on `s \ T_d` and from
  below on `T_d \ s`, two sets of equal cardinality.
- `minorNorm_diagonal_le`: if `|a_i|` increases with `i`, then
  `minorNorm F n d (diagonal a) ≤ ∏_{i ∈ T_d} |a_i|`, because the minors of a diagonal matrix
  are `0` off the diagonal and products of entries on it
  (`Archimedean.CompoundMinorProduct.minor_diagonal`).
- `card_filter_top_le`, `sum_top_eq`, `sum_Ioi_left`, `sum_Ioi_right`, `sum_Ioo_natCast_of_pos`:
  counting identities. The index `i` lies in `T_d` for exactly `i` values of `d` with
  `0 < d < n`, so `∑_{0<d<n} ∑_{i ∈ T_d} ℓ_i = ∑_i i ℓ_i`; also
  `∑_i ∑_{j>i} ℓ_i = ∑_i (n - 1 - i) ℓ_i`, `∑_i ∑_{j>i} ℓ_j = ∑_j j ℓ_j` and
  `∑_{0<d<n} d = n(n-1)/2`.
- `two_mul_sum_top_eq`: for `0 < n` and `ℓ : Fin n → ℝ`,
  `2 ∑_{0<d<n} ((d/n) ∑_i ℓ_i - ∑_{i ∈ T_d} ℓ_i) = ∑_{i<j} (ℓ_i - ℓ_j)`. Both sides equal
  `∑_i (n - 1 - 2i) ℓ_i` by the counting identities.
- `prod_div_le_minorSphericalWeight_sq`: for `0 < n` and units `a_1, …, a_n` with `|a_i|`
  increasing,

  `∏_{i<j} |a_i| / |a_j| ≤ minorSphericalWeight F n (diag a)^2`,

  where `diag a` is `Langlands.GeneralLinear.Iwasawa.diagonalUnits a`. By
  `minorNorm_diagonal_le` the weight is at least
  `Y = ∏_{0<d<n} |det(diag a)|^{d/n} / ∏_{i ∈ T_d} |a_i|`. Taking logarithms with
  `ℓ_i = log |a_i|` and using `two_mul_sum_top_eq`, `log (Y^2) = ∑_{i<j} (ℓ_i - ℓ_j)`, which is
  the logarithm of the left side; so the left side equals `Y^2`, and `Y^2` is at most the square
  of the weight.

## Mathematical context

For `a_i = ϖ^{λ_i}` with `λ_1 ≥ ⋯ ≥ λ_n` the absolute values `|a_i| = q^{-λ_i}` increase, and the
matrix lies in Waldspurger's closed chamber for the upper triangular Borel subgroup (J.-L.
Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
J. Inst. Math. Jussieu 2 (2003), I.1, printed p. 240). There `minorNorm_diagonal_le` is an
equality for `d ≤ n`, which covers the factors `0 < d < n` of the weight, and the weight is
`δ₀^{1/2}`. The lemma allows every `d : ℕ`; for `d > n` the minor norm is `0` and the product
is `∏_i |a_i|`, so there the inequality is strict, which does not affect the weight. The module
proves only the inequality, which is the direction needed to bound the spherical function `Ξ`
from above by the weight (`Langlands.BaseChange.GeneralLinearActualXiBound`). The Cartan decomposition used with these
lemmas is `Langlands.GeneralLinear.Cartan.cartanDecomposition` (Waldspurger I.1 (4), printed
p. 241).
