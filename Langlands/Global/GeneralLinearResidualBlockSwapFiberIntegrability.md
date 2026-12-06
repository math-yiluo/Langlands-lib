# Integrability of local fibers of an integrable adelic block-matrix function

Let `F` be a number field, `v` a finite place, and `localBlockSwapMeasure r t v`
the additive Haar measure on the `(t + 1) × (r + 1)` matrices over the
completion at `v` that gives the integral matrices mass one. `LocalQuotient r t v`
is the quotient of these matrices by the integral matrices.

## Local coset sums

`localCosetNormSum v k` is the extended nonnegative real number
`∑' y, ‖k (Quotient.out y)‖ₑ` for a complex function `k` of a local matrix, the
sum running over `LocalQuotient r t v` with the coset representatives
`Quotient.out y` chosen by `Quotient.out`.

`lintegral_enorm_localBlockSwap`: if a function `k` of a local matrix satisfies
`k (X + Y) = k X` for every matrix `Y` with integral entries, then
`∫⁻ X, ‖k X‖ₑ = localCosetNormSum v k` for `localBlockSwapMeasure r t v`. For such
`k` the sum does not depend on the choice of representatives. No measurability of
`k` is assumed. The proof splits the space into the countably many integral cosets;
each coset is a translate of the integral matrices, on which `k` is constant
and which has measure one.

## Summability at almost every base point

`ae_tsum_enorm_localTranslate_lt_top`: let `haar` be a left-invariant measure on
the adelic `(t + 1) × (r + 1)` matrices, `A` a finite set of finite places with
`v ∉ A`, and `f` integrable for `haar`. Then for `haar`-almost every `Z` in
`integralOutside F r t A`,
`localCosetNormSum v (blockSwapLocalFiber v f Z) < ∞`, where
`blockSwapLocalFiber v f Z X = f (localMatrix v X + Z)`; that is,
`∑' y, ‖f (localMatrix v (Quotient.out y) + Z)‖ₑ < ∞`.

The translates of `integralOutside F r t A` by the local coset representatives
at `v` are disjoint and cover `integralOutside F r t (cons v A)`
(`pairwise_disjoint_cell`, `iUnion_cell`), and translation preserves `haar`.
By Tonelli's theorem for series (`lintegral_tsum`), the integral over
`integralOutside F r t A` of the sum of norms equals the integral of `‖f‖ₑ` over
`integralOutside F r t (cons v A)`, which is finite. A function with finite
integral is finite almost everywhere (`ae_lt_top'`).

## Fiber integrability

`ae_integrable_blockSwapLocalFiber`: with `haar`, `A`, `v ∉ A` and `f` as above,
assume that for almost every `Z` in `integralOutside F r t A` the local fiber
`X ↦ f (localMatrix v X + Z)` is almost everywhere strongly measurable for
`localBlockSwapMeasure r t v` and invariant under translation by matrices with
integral entries. Then for almost every such `Z` the local fiber is integrable
for `localBlockSwapMeasure r t v`. Its norm integral is the coset sum of the
first section, which is finite by the second.

This supplies the integrability condition required by
`setIntegral_integralOutside_cons_eq_mul_of_fiberIntegral` from the global
integrability of `f`.
