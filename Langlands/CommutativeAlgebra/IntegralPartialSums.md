# Integrality of the partial sums of a polynomial relation

The module `Langlands.CommutativeAlgebra.IntegralPartialSums` proves a classical lemma on
integral elements and its consequence for valuations: in an algebraic extension of a valued
field, an element of valuation at most `1` is a quotient of two elements integral over the
valuation ring, with a denominator of valuation `1`. This is the argument showing that the
localizations of the integral closure of a valuation ring at its maximal ideals are valuation
rings. The statements are given in the form needed to compare the inertia group of a maximal
ideal of an integral closure with the inertia group of a valuation; the proofs are direct and
follow no particular source.

## Statements

Let `R` be a commutative ring, `A` a commutative `R`-algebra that is a domain, `x : A`,
`a : ℕ → R` and `d : ℕ` with `∑ i ∈ range (d + 1), a i • x ^ i = 0`.

- `sum_Icc_smul_pow_mul_pow` (for any commutative `R`-algebra `A`): for `j ≤ d + 1`,
  `(∑ i ∈ Icc j d, a i • x ^ (i - j)) * x ^ j = -∑ i ∈ range j, a i • x ^ i`.
- `isIntegral_sum_Icc_smul_pow`: for every `j : ℕ`, the partial sum
  `∑ i ∈ Icc j d, a i • x ^ (i - j)` is integral over `R`.

Let `F` and `Ω` be fields with an algebra structure of `Ω` over `F`, and `v` a valuation on `Ω`
with values in a linearly ordered commutative group with zero.

- `exists_isIntegral_mul_eq_of_valuation_le_one`: let `R` be a subring of `Ω` containing
  `algebraMap F Ω a` for every `a : F` with `v (algebraMap F Ω a) ≤ 1`. If `x : Ω` is algebraic
  over `F` and `v x ≤ 1`, there are `s b : Ω`, both integral over `R`, with `v s = 1` and
  `x * s = b`.

## Proofs

- `sum_Icc_smul_pow_mul_pow`: multiplying the partial sum by `x ^ j` gives
  `∑ i ∈ Icc j d, a i • x ^ i`, and the relation splits as the sum over `range j` plus the sum
  over `Icc j d`.
- `isIntegral_sum_Icc_smul_pow`: let `N` be the `R`-submodule of `A` spanned by
  `1, x, …, x ^ d`; it is finitely generated and contains `1`. Write `s` for the partial sum at
  `j`. For `i < j`, the product `s * x ^ i` is a combination of the powers `x ^ (l - j + i)`
  with `j ≤ l ≤ d`, of exponent at most `d`. For `j ≤ i ≤ d`, by the previous lemma
  `s * x ^ i = -(∑ l ∈ range j, a l • x ^ l) * x ^ (i - j)`, a combination of powers of exponent
  less than `i`. So multiplication by `s` maps `N` into itself, and `s` is integral by Mathlib's
  `isIntegral_of_smul_mem_submodule`.
- `exists_isIntegral_mul_eq_of_valuation_le_one`: let `f` be a nonzero polynomial over `F` with
  root `x`. Among its coefficients take those of largest valuation, and let `j` be the largest
  index of such a coefficient. Dividing `f` by its coefficient of index `j` gives a relation
  `∑ aᵢ xⁱ = 0` whose coefficients are images of elements of `F` of valuation at most `1`, hence
  in `R`, with `a_j = 1` and `v (aᵢ) < 1` for `i > j`. The partial sum
  `s = ∑ i ∈ Icc j d, aᵢ x ^ (i - j)` is `1` plus terms of valuation less than `1`, because
  `v x ≤ 1`; so `v s = 1`. In particular `j ≠ 0`, the partial sum at `0` being the relation
  itself, which is zero. With `j = j' + 1`, the product `x * s` is the partial sum at `j'` minus
  `a_{j'}`. Both `s` and `x * s` are integral over `R` by the previous theorem.
