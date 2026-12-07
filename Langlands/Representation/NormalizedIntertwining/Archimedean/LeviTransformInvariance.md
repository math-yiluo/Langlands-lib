# Invariance properties of the Levi product transform

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInvariance`.

Let `F` be `ℝ` or `ℂ` (any `RCLike` field), `B` a block shape of `N`, `K_M = ∏_i K_{N_i}` the
compact block Levi (`compactLevi F B`, the block diagonal matrices with unitary diagonal blocks)
and `U` the unipotent radical of the standard upper block parabolic (`B.unipotentSubgroup F`).
For words `D i j`, coefficients `c i j` and measures `ν i j` on `K_{N_i}`, let
`Q = leviDistributionTransform B D c ν` be the Levi product transform

`Q f(g) = ∑_j (∏_i c_i(j_i)) ∫_{K_M} (R(D_j) R(g) f)(k) d(⊗_i ν_i(j_i))(k)`.

"Skew-Hermitian words" means that every letter `X` of every `D i j` satisfies `Xᴴ = -X`.

## Main statements

- `leviDistributionTransform_congr_compactLevi B D c ν hD hf₁ hf₂ h`: for skew-Hermitian words
  and smooth `f₁, f₂`, if `R(g₁) f₁` and `R(g₂) f₂` agree on `K_M`, then
  `Q f₁(g₁) = Q f₂(g₂)`.
- `leviDistributionTransform_unipotent_mul B D c ν hD hf hU hu g`: for skew-Hermitian words, if
  `f` is smooth and `f(u g) = f(g)` for all `u ∈ U` and all `g`, then `Q f(u g) = Q f(g)` for all
  `u ∈ U` and all `g`.
- `iteratedRightDerivative_leviDistributionTransform B D c ν hν hf Xs`: for finite measures and
  smooth `f`, `R(Xs) Q f = Q R(Xs) f` for every word `Xs` (with `R(Xs)` the iterated right
  derivative `iteratedRightDerivative F Xs`).
- `leviDistributionTransform_mem_kFiniteVectors B D c ν hν hf hfin`: for finite measures, if `f`
  is smooth and `K`-finite under right translation by `K = unitaryCompact F N`, then so is `Q f`.

The last two statements assume that each `K_n` carries its Borel σ-algebra.

## Origin

These are the standard properties of the operator `f ↦ (g ↦ Λ(R(g) f |_{K_M}))` defined by a
finite-order distribution `Λ` on the compact Levi subgroup `K_M`: it commutes with right
translations and with right derivatives, and since `K_M` normalizes `U`, it preserves left
`U`-invariance.

## Proof

- `leviDistributionTransform_congr_compactLevi`: every letter of the Levi word of skew-Hermitian
  block words is a direction of `K_M` (`mem_compactLeviDirections_of_mem_leviWord`, module
  `LeviTransformExchange`), and iterated right derivatives along such directions at points of
  `K_M` only depend on the values on `K_M` (`iteratedRightDerivative_eqOn_compactLevi`, module
  `LeviCurve`). Hence the integrands of the two transforms agree at every point, and so do the
  integrals and the sums.
- `leviDistributionTransform_unipotent_mul`: for `y` in `K_M` write
  `y u g = (y u y⁻¹)(y g)`. Since the Levi normalizes `U`
  (`BlockShape.levi_conj_mem_unipotentSubgroup`), `y u y⁻¹ ∈ U`, so
  `R(u g) f(y) = f(y g) = R(g) f(y)` on `K_M`, and the previous statement applies.
- `iteratedRightDerivative_leviDistributionTransform`: induction on the word, using
  `R(X) Q h = Q R(X) h` for smooth `h` (`leviDistributionTransform_smooth`, module
  `LeviTransformSmooth`) applied to `h = R(Xs) f`.
- `leviDistributionTransform_mem_kFiniteVectors`: let `V` be the span of the right translates
  `R(k) f`, `k ∈ K`, which is finite-dimensional. Its elements are smooth, so `Q` restricts to a
  linear map on `V` (`leviDistributionTransform_add`, `leviDistributionTransform_smul`, module
  `LeviTransformFlat`). Since `R(k) Q f = Q R(k) f`
  (`leviDistributionTransform_rightTranslation`), the span of the translates of `Q f` lies in the
  image of `V`, which is finite-dimensional.
