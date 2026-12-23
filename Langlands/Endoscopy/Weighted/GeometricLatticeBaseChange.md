# The geometric Lie lattice as the Lie lattice of an extended model

Let `F` be a nonarchimedean local field with separable closure `K`, let `ν` be the normalized
additive valuation `LocalField.algebraicExtensionAddValuation F K`, and let `B` be an integral
model over `𝒪[F]` of an affine group `G` over `F`. The geometric lattice
`LocalModel.geometricLattice B` is the set of finite sums `∑ aᵢ • yᵢ` in the Lie algebra of
`G_K`, where `ν aᵢ ≥ 0` and each `yᵢ` is the extension to `K` of a vector of
`RationalLie.lattice B`.

The module compares this set with the Lie lattice of the model `B.baseChange O K` of `G_K`, for a
domain `O` with fraction field `K` (given as an `𝒪[F]`-algebra compatibly with `K`) whose image in
`K` is exactly `{z | 0 ≤ ν z}`. An example is the ring of integers of `K`.

## Statements

- `zero_mem_geometricLattice`, `add_mem_geometricLattice`: the geometric lattice contains `0` and
  is closed under addition.
- `smul_extend_mem_geometricLattice`: `a • y_K` lies in the geometric lattice when `ν a ≥ 0` and
  `y` lies in `RationalLie.lattice B`.
- `extendedLie O`: the `K`-linear identification of the Lie algebra `lieKernel G K` of `G` over
  `K` with the generic Lie algebra `GenericLie O G_K` of the base change `G_K`, that is, the
  inverse of `Lie.kernelBaseChangeLinearEquiv F K G K`. `extendedLie_extend` records that it sends
  the extension `y_K` of a rational vector `y` to `GenericLie.baseChange 𝒪[F] O G y`.
- `extendedLie_symm_smul_mem`: for `a ∈ O` and an integral tangent vector `X` of `B`, the vector
  of `lieKernel G K` corresponding to `a • X_O` lies in the geometric lattice, where `X_O` is
  the extension `IntegralModel.lieModuleBaseChange` of `X` to the model over `O`.
- `mem_geometricLattice_iff_baseChange`: if `B` is smooth, then for every `x` in the Lie
  algebra of `G` over `K`,
  `x ∈ geometricLattice B ↔ extendedLie O x ∈ (B.baseChange O K).lieLattice`.

## Proof

`extendedLie_symm_smul_mem`: `IntegralModel.lieMap_baseChange` identifies the image of `X_O`
under the Lie map of the extended model with `GenericLie.baseChange 𝒪[F] O G (B.lieMap X)`, and
`extendedLie_extend` identifies this with the extension of the rational lattice vector
`B.lieMap X`. The scalar `a` acts on `GenericLie O G_K` through its image in `K`
(`GenericLie.smul_def`), which has nonnegative valuation by the hypothesis on `O`.

`mem_geometricLattice_iff_baseChange`, forward direction: a sum `∑ aᵢ • yᵢ,K` is sent to
`∑ oᵢ • GenericLie.baseChange 𝒪[F] O G yᵢ` with `oᵢ ∈ O` mapping to `aᵢ`, and each summand lies in
the Lie lattice of the extended model by `IntegralModel.baseChange_mem_lieLattice`. Smoothness is
not used here.

Reverse direction: write `extendedLie O x` as the image of an integral tangent vector `z` of the
model over `O`. Since `B` is smooth, `Lie.smoothKernelScalarExtension` identifies the Lie module
of `B` over `O` with `O ⊗[𝒪[F]] Lie(B)`; composed with the inverse of
`Lie.kernelBaseChangeLinearEquiv 𝒪[F] O B.group O`, it identifies `O ⊗[𝒪[F]] Lie(B)` with the
Lie module of `B.baseChange O K`, so `z` is the image of a tensor `u`. Induction on `u`: sums
are handled by `add_mem_geometricLattice`, and a pure tensor `a ⊗ X` is sent to `a • X_O`
(`Lie.smoothKernelScalarExtension_tmul`), which is `extendedLie_symm_smul_mem`.
