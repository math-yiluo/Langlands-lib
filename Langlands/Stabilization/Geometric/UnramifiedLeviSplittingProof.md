# Proof of the reduction of (8.2) to one place

The module `Langlands.Stabilization.Geometric.UnramifiedLeviSplittingProof` proves
`UnramifiedLeviReductionStatement` from `Langlands.Stabilization.Geometric.UnramifiedLeviSplitting`
as `unramifiedLeviReduction`. That theorem is the pair of `unramifiedLeviSingle` and
`unramifiedLeviSplitting`. The argument follows J. Arthur, *A stable trace formula I. General
expansions* (2002), §8, pp. 106–107.

## Splitting of the functions (8.1)

`transferred_eq_sum` writes `r^L_M(ℓ) = Σᶠ_k Δ(ℓ, k) r^L_M(k)` as a finite sum over any finite
set `s` containing the support of `k ↦ Δ(ℓ, k)` (Mathlib's `finsum_eq_sum_of_support_subset`):
a summand outside `s` has the factor `Δ(ℓ, k) = 0`.

`transferred_mul` proves
`r^L_M(ℓ₁ℓ₂) = Σ_{L₁,L₂} d^L_M(L₁,L₂) r^{L₁}_M(ℓ₁) r^{L₂}_M(ℓ₂)` in five steps. Let `s_i` be
the finite support of `Δ(ℓ_i, ·)` (from `transferFactor_finite`), as a `Finset`.

1. The product map `(k₁, k₂) ↦ k₁k₂` is bijective (`mul_bijective`). Mathlib's `finsum_comp`
   therefore turns the sum over `K(M_F)` defining `r^L_M(ℓ₁ℓ₂)` into a sum over pairs `(k₁, k₂)`.
2. By `transferFactor_mul`, the summand at `(k₁, k₂)` is `Δ(ℓ₁,k₁) Δ(ℓ₂,k₂) r^L_M(k₁k₂)`. It
   vanishes off `s₁ × s₂`, so the sum is a finite sum over `s₁ ×ˢ s₂`. In it, substitute the
   splitting formula `WeightedSplits` for `r^L_M(k₁k₂)`.
3. On the right side, write each `r^{L_i}_M(ℓ_i)` as a sum over `s_i` by `transferred_eq_sum`,
   write the double sum over `L₁, L₂` as one sum over `Levi × Levi` (`Fintype.sum_prod_type'`),
   and expand each product of a sum over `s₁` and a sum over `s₂` as a sum over `s₁ ×ˢ s₂`
   (`Finset.sum_mul_sum`, `Finset.mul_sum`, `Finset.sum_product`).
4. Interchange the sum over `Levi × Levi` with the sum over `s₁ ×ˢ s₂` (`Finset.sum_comm`).
5. Both sides are now sums over `s₁ ×ˢ s₂`. For each pair `(k₁, k₂)`, write the left side's double
   sum over `L₁, L₂` as one sum over `Levi × Levi`, move the factor `Δ(ℓ₁,k₁) Δ(ℓ₂,k₂)` inside it
   (`Finset.mul_sum`), and compare term by term, by `ring`.

## Induction on the number of places

`identity_of_card` proves, by induction on `n`, that (8.2) holds for every `L` on every set `F` of
`n + 1` places, assuming both splitting formulas and (8.2) at single places.

- For `n = 0`, `F` is a singleton `{p}` (`Finset.card_eq_one`), and the hypothesis applies.
- For the inductive step, choose `p ∈ F` and split `F = {p} ∪ (F ∖ {p})` (`Finset.insert_erase`),
  where `F ∖ {p}` has `n + 1` elements. Every `ℓ'` on `F` is a product `ℓ'₁ℓ'₂`
  (`endoMul_surjective`). Expand `r^L_M(ℓ)` by `transferred_mul` and `r^{L,E}_M(ℓ')` by
  `EndoscopicSplits`. The two sums agree term by term, by the single-place hypothesis for `L₁` at
  `p` and the induction hypothesis for `L₂` on `F ∖ {p}`.

`unramifiedLeviSplitting` combines `transferred_mul` with `identity_of_card`, applied with
`n = |F| − 1`.

## One place

`transferred_eq_zero_of_twist` is Kottwitz's vanishing argument. Let `θ` be a bijection of the
classes with `r^L_M(θk) = r^L_M(k)` and `Δ(ℓ, θk) = c Δ(ℓ, k)`, where `c ≠ 1`. Reindexing the sum
by `θ` (`finsum_comp_equiv`) gives `r^L_M(ℓ) = c r^L_M(ℓ)`. The summand has finite support, so
`mul_finsum'` applies. Hence `(1 − c) r^L_M(ℓ) = 0`, and `r^L_M(ℓ) = 0`.

`identity_single` derives (8.2) at one place from `SingleInputs`. By `germ` it suffices to prove
the identity on `regular`.

- If `M'` ramifies at `p`, the endoscopic side vanishes (`endoscopic_eq_zero`). The function
  `r^L_M(ℓ)` vanishes by `transferred_eq_zero_of_twist`, applied with `twist`, `weighted_twist`
  and the constant from `factor_twist`.
- Otherwise the identity on `regular` is `fundamental`.

`unramifiedLeviSingle` is `identity_single`.
