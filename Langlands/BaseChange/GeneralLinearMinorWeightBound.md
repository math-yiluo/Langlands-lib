# The minor weight of `GL_n` is bounded by Harish-Chandra's `Ξ`

Module `Langlands.BaseChange.GeneralLinearMinorWeightBound`.

Let `F` be a nonarchimedean local field with normalized absolute value
`|·| = LocalField.residueNormalizedAbsoluteValue F`, and `G = GL_n(F)`. The module
`Langlands.BaseChange.GeneralLinearSchwartzWeights` defines the minor weight

  `Ξ_minor(y) = minorSphericalWeight F n y = ∏_{0 < d < n} |det y|^{d/n} / minorNorm F n d y`,

where `minorNorm F n d y` is the largest absolute value of a `d × d` minor of `y`. This module
compares it with Waldspurger's spherical function `Ξ = rationalXi hKc hPK` on the rational
points of `GL_n` (module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights`,
Waldspurger II.1: `Ξ(g) = ∫_K δ₀(p(kg))^{1/2} dk`). The main result is

  `Ξ_minor(g) ≤ Ξ(g)` for all `g`,

for a compact open subgroup `K` of integral matrices with `G = P₀(F) K`, where `P₀(F)` is the
upper triangular group. It is used with the square integrability of `Ξ` to control
`Ξ_minor` in the proof of `EllipticSchwartzOrbitalNearbyFinitenessStatement`.

The cocharacter `ν` of the diagonal torus `iD` has strictly decreasing coordinates, so that
`P₀(F) = standardParabolicPoints iD ν ∅` is the upper triangular group
(`mem_standardParabolicPoints_iff`, module `Langlands.BaseChange.GeneralLinearMinimalModulus`).
`eG = GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F` identifies the rational
points with `GL_n(F)`.

## Results

**Exponent identities** (for real or positive sequences indexed by `ℕ`).

- `sum_range_sum_range_sub`, `sum_Ioo_sum_Ico`, `sum_Ioo_natCast`: rearrangements of finite sums.
- `two_mul_sum_Ioo_eq`: for reals `a 0, …, a (n - 1)` with sum `D`,
  `2 ∑_{0 < d < n} (d D / n - ∑_{n - d ≤ k < n} a k) = ∑_{c < n} ∑_{i < c} (a i - a c)`.
- `prod_Ioo_rpow_div_prod_Ico_eq_sqrt`: for positive `t 0, …, t (n - 1)` with product `D`,
  `∏_{0 < d < n} D^{d/n} / ∏_{n - d ≤ k < n} t k = (∏_{c < n} ∏_{i < c} t i / t c)^{1/2}`
  (the multiplicative form of the previous identity, with `a = log t`).

**Upper triangular minors.**

- `minor_self_of_isUpperTriangular`: a principal minor of an upper triangular matrix is the
  product of the corresponding diagonal entries.
- `lastIndices n d hd`: the `d`-element subset `{n - d, …, n - 1}` of `Fin n`;
  `prod_lastIndices` rewrites products over it as products over `Ico (n - d) n`.
- `prod_le_minorNorm_of_isUpperTriangular`: for upper triangular `A` and `d ≤ n`,
  `∏_{n - d ≤ k < n} |A_kk| ≤ minorNorm F n d A`.

**Rational points.**

- `entryNorm_le_one_of_mem_standardIntegralModel`: integral points of the standard integral model
  of `GL_n` (`GroupScheme.GeneralLinear.standardIntegralModel`) have entries of absolute value at
  most `1`.
- `minorSphericalWeight_le_sqrt_rationalMinimalModulus`: for `p ∈ P₀(F)`,
  `Ξ_minor(p) ≤ δ₀(p)^{1/2}`, where `δ₀ = rationalMinimalModulus iD ν`.
- `minorSphericalWeight_le_rationalXi`: if `K` is a compact open subgroup with
  `IsIwasawaPair P₀(F) K` whose elements have entries of absolute value at most `1`, then
  `Ξ_minor(eG g) ≤ Ξ(g)` for every rational point `g`.

## Proofs

**On `P₀(F)`.** Let `p` be upper triangular with diagonal entries `t_0, …, t_{n-1}` (as
`diagonalEntry`), and `D = ∏ |t_k| = |det p|`. Using only the principal minor on the last `d`
rows and columns, `minorNorm F n d p ≥ ∏_{n - d ≤ k < n} |t_k|`, so
`Ξ_minor(p) ≤ ∏_{0 < d < n} D^{d/n} / ∏_{n - d ≤ k < n} |t_k|`. By
`prod_Ioo_rpow_div_prod_Ico_eq_sqrt` the right side is
`(∏_{c < n} ∏_{i < c} |t_i| / |t_c|)^{1/2}`, which is `δ₀(p)^{1/2}` by
`rationalMinimalModulus_apply` (module `Langlands.BaseChange.GeneralLinearMinimalModulus`).
The last `d` indices are the right choice: the first `d` indices would give `δ₀(p)^{-1/2}`
instead.

The identity `two_mul_sum_Ioo_eq` is checked by expanding both sides as linear combinations of the
`a k`: the coefficient of `a k` is `n - 1 - 2k` on both sides, using
`∑_{0 < d < n} d = n (n - 1) / 2`.

**On `G`.** The minor weight is invariant under left and right multiplication by matrices whose
entries, and those of their inverses, have absolute value at most `1`
(`minorSphericalWeight_mul_of_entryNorm_le_one`, module
`Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundReduction`). For `k ∈ K` write
`k g = p k'` with `p ∈ P₀(F)`, `k' ∈ K` (`exists_iwasawaFactor`). Then
`Ξ_minor(g) = Ξ_minor(k g) = Ξ_minor(p) ≤ δ₀(p)^{1/2}`, and `δ₀(p)^{1/2}` is the Iwasawa weight
`iwasawaWeight hPK δ₀ (k g)` (`iwasawaWeight_mul`, using that `δ₀` is trivial on `P₀(F) ∩ K`,
`rationalMinimalModulus_eq_one`). Integrating this bound over `k` against the Haar probability
measure of `K` (`integrable_iwasawaWeight_mul`) gives `Ξ_minor(g) ≤ Ξ(g)`.
