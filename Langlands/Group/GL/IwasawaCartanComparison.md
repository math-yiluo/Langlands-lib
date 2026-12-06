# Iwasawa exponents on Cartan cells of `GL_n`

This module, in the namespace `Langlands.GeneralLinear.IwasawaCartan`, compares the two standard
coordinates of an element of `GL_{m+1}(F)`, for a nonarchimedean local field `F` (any field with
`[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`) and a uniformizer `π` of
order one:

- the Cartan exponent: `g = k₁ ϖ^λ k₂` with `k₁, k₂ ∈ GL_{m+1}(𝒪)` (the subgroup
  `PositiveSpherical.maximalCompact F m`) and `λ` decreasing, where `ϖ^λ = Iwasawa.torus π λ` is
  the diagonal matrix with entries `π^{λ_a}`;
- the Iwasawa exponent `μ = PositiveSpherical.iwasawaExponent hπ g`, defined by `g = u ϖ^μ k`
  with `u` upper unipotent and `k ∈ GL_{m+1}(𝒪)`.

The main theorem is a degree inequality, in the form needed to compare Harish-Chandra type
majorants written in the two coordinates. It is a consequence of the analogue for `GL_n(F)` of
Kostant's convexity theorem (that `μ` lies in the convex hull of the Weyl orbit of `λ`), but the
module proves it directly from tail-sum inequalities, without the convexity statement:

```text
theorem degree_iwasawaExponent_le (hk₁ : k₁ ∈ maximalCompact F m) (hk₂ : k₂ ∈ maximalCompact F m)
    (hlam : Antitone lam) :
    CartanQuotient.degree (iwasawaExponent hπ (k₁ * torus π lam * k₂)) ≤ CartanQuotient.degree lam
```

where `CartanQuotient.degree λ = ∑_{i<j} (λ_i - λ_j)`. Since `q^{-degree λ}` is the modulus of the
upper Borel subgroup at `ϖ^λ`, this says that the modulus at the Iwasawa torus part of an element
is at least the modulus at its dominant Cartan representative.

The module also proves `iwasawaExponent_eq_of_ord_eq_one`: the Iwasawa exponent does not depend on
which element of order one is used as the uniformizer.

## Statements

- `tailSum λ i = ∑_{a ≥ i} λ_a`, using the increasing enumeration `tailIndex i` of the indices
  `i, …, m`.
- `tailSum_le_tailSum_iwasawaExponent`: for `μ` the Iwasawa exponent of `k₁ ϖ^λ k₂`, with
  integral `k₁, k₂` and decreasing `λ`, `tailSum λ i ≤ tailSum μ i` for every `i`.
- `sum_iwasawaExponent`: `∑_a μ_a = ∑_a λ_a`.
- `degree_iwasawaExponent_le`: the inequality above.

The first two are inequalities for the tails in the fixed order `i, …, m` together with the
equality of the totals; by step 7 below they give the degree inequality. They are weaker than
the statement that `μ` lies in the convex hull of the Weyl orbit of `λ` (Kostant's convexity
theorem; B. Kostant, *On convexity, the Weyl group and the Iwasawa decomposition*, Ann. Sci. ÉNS
6 (1973), Theorem 4.1, for real semisimple groups). That statement would need the inequality
for every set of indices, not only for the tails. For example `λ = (1, 0)` and `μ = (-1, 2)`
satisfy both comparisons, but `μ` is not in the convex hull of `(1, 0)` and `(0, 1)`. Only the
degree inequality is formalized.

## Proof

1. **Degree through tail sums** (`degree_eq`). On `Fin (m + 1)`,
   `∑_{i<j} (λ_i - λ_j) = (m + 2) ∑_a λ_a - 2 ∑_i tailSum λ i`. Exchanging the order of summation,
   both sides equal `∑_a (m - 2a) λ_a`: the index `a` occurs in `a + 1` tail sums; in the pairs
   `i < j` it is the smaller index `m - a` times and the larger index `a` times.
2. **Tail sums of a decreasing tuple** (`tailSum_le_sum_embedding`). For decreasing `λ`, the sum
   of `λ` over any `m + 1 - i` distinct indices is at least `tailSum λ i`, the sum over the last
   `m + 1 - i` indices.
3. **Cartan minor bound** (`abv_det_submatrix_le`). If `A` and `C` have integral entries, every
   minor of size `m + 1 - i` of `A ϖ^λ C` has absolute value at most `q^{-tailSum λ i}`. The minor
   of the product splits as `A.submatrix rows id * (ϖ^λ C).submatrix id cols`, and the rectangular
   Cauchy–Binet formula `Spherical.det_rectangular_mul_eq_sum_embeddings` writes its determinant as
   a sum over injections `f`; each term is a product of entries of `A`, of `∏_r π^{λ_{f r}}` and of a
   minor of `C`. The ultrametric bound on sums
   (`BaseChange.residueNormalizedAbsoluteValue_sum_le`), the integrality of the entries and of the
   minors of `C` (`BaseChange.abs_det_le_one`), the formula `|π^e| = q^{-e}`
   (`abv_uniformizer_zpow`) and step 2 give the bound.
4. **Tail minors of `u ϖ^μ`** (`det_submatrix_tailIndex_upper`, `det_upper`). For `u` upper
   unipotent, the bottom-right minor of `u ϖ^μ` on the indices `i, …, m` is `∏_{a ≥ i} π^{μ_a}`,
   since that submatrix is itself upper triangular with diagonal entries `π^{μ_a}`; in particular
   `det (u ϖ^μ) = ∏_a π^{μ_a}`.
5. **Tail sums** (`tailSum_le_tailSum_iwasawaExponent`). Write `g = k₁ ϖ^λ k₂ = u ϖ^μ k`. Then
   `u ϖ^μ = k₁ ϖ^λ (k₂ k⁻¹)` with `k₂ k⁻¹` integral (`abv_entry_le_one`). Comparing the tail minor
   of step 4 with the bound of step 3 gives `q^{-tailSum μ i} ≤ q^{-tailSum λ i}`, and `q > 1`.
6. **Sums** (`sum_iwasawaExponent`). Taking absolute values of determinants in the same identity,
   with `|det| = 1` on `GL_{m+1}(𝒪)` (`BaseChange.abs_det_integralGL`), gives
   `q^{-∑ μ} = q^{-∑ λ}`.
7. **Conclusion.** By step 1 the inequality on degrees is the sum over `i` of the inequalities of
   step 5, given the equality of step 6.

**Independence of the uniformizer** (`iwasawaExponent_eq_of_ord_eq_one`). Two elements `π, π'` of
order one have the same valuation (`valuation_eq_of_ord_eq_one`), so `w = π' π⁻¹` is a unit of `𝒪`.
Then `ϖ'^μ = ϖ^μ · diag(w^{μ_a})` with the diagonal factor in `GL_{m+1}(𝒪)`. So an Iwasawa
decomposition `g = u ϖ'^μ k` for `π'` is rewritten as `g = u ϖ^μ (diag(w^{μ_a}) k)`, an Iwasawa
decomposition for `π` with the same exponent `μ`, and the uniqueness of the exponent
(`Iwasawa.exponent_eq`, in `Representation/Whittaker/Iwasawa.lean`) gives the claim.

## Dependencies

Imports: `Langlands.Group.GL.IwasawaSphericalFunction` (the Iwasawa exponent; through it the
Iwasawa decomposition of `Representation/Whittaker/Iwasawa.lean` and the uniqueness of its exponent),
`Langlands.Group.GL.CartanQuotientDefinitions` (`CartanQuotient.degree`),
`Langlands.Representation.RankinSelberg.FiniteCauchyBinet` (the rectangular Cauchy–Binet formula),
`Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan` (ultrametric and integral determinant
bounds) and `Langlands.Group.GL.PositiveIntertwiningSpherical` (`PositiveSpherical.maximalCompact`
and the diagonal units in it).
