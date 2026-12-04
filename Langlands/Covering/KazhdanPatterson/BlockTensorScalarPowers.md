# Scalar power lifts on the restricted block tensor

This module works with one ambient central extension `σ` of `GL_r(F)` by a
commutative group `A`, a standard block shape `B` of `r`, block extensions
`κ i` of `GL_{B.size i}(F)`, and the twisted block cocycles built from them.
For a scalar `a ∈ Fˣ`, `scalarPowerLift σ e a` (from `KPScalarPowerValues`) is
the value of the canonical section of `σ` at the scalar matrix `a ^ e I`.

## Tensor action on decomposable vectors

`FiniteTensor.external_apply_of_smul` is the elementary fact that an external
tensor product of finitely many representations sends `v` to `(∏ i, b i) • v`
at a tuple `x`, provided the `i`-th representation acts at `x i` by the scalar
`b i`. The proof is induction over the generators of `PiTensorProduct` together
with multilinearity of `tprod`.

## The scalar power lifts in the power subgroups

`scalarPowerBlocks B e a` is the tuple whose `i`-th block is `a ^ e I` of size
`B.size i`. Its determinant is `(a ^ (B.size i)) ^ e`, an `e`-th power, so the
tuple lies in the determinant-power Levi `BlockPowerLevi B e F`.

`coveredLeviScalarPowerLift B e σ a` is `scalarPowerLift σ e a`, viewed in
`powerLeviPreimage B e σ`. It belongs there because its image `a ^ e I` is the
block embedding of `scalarPowerBlocks B e a`. Likewise
`blockScalarPowerLift B e κ H c i a` is the section value of the twisted block
cocycle at `a ^ e I`, viewed in the determinant-power preimage of the `i`-th
block.

`localAmbientPowerPresentation_projection_blockScalarPowerLift` concerns a
comparison `m` of the block Levi cocycle with `σ` whose cochain is identically
`1`. The projection of `localAmbientPowerPresentation` sends the tuple of block
lifts to `coveredLeviScalarPowerLift B e σ a`. Both sides have the same image in
`GL_r(F)`. The coefficient of the projection is the product of the block
coefficients, all equal to `1`, times the value of the cochain, which is `1` by
hypothesis.

## The scalar power lift on the restricted block tensor

The restricted block tensor `coveredLeviBlockPowerTensor`, built from genuine
smooth representations `π i` of the block covers, is a representation of
`coveredLeviPowerSubgroup B e σ`.
`coveredLeviBlockPowerTensor_scalarPowerLift` assumes an identity comparison
cochain and that the block lift of `a ^ e I` acts on each `π i` by a scalar
`b i`. Under these hypotheses it shows that the ambient lift of `a ^ e I` acts on
the restricted block tensor by `∏ i, b i`. The proof rewrites the ambient lift as
the projection of the block lifts, applies the Library projection formula
`coveredLeviPowerTensor_projection` and then the tensor fact above.

## Compatible characters of the ambient centre

`centralCharacterCompatible_iff_scalarPowerLift` has the following hypotheses:

* `r` is positive, `(e : F) ≠ 0`, and every element of `A` has `e`-th power `1`;
* `σ` restricted to the diagonal torus is `torusPairing H c` for a skew pairing
  `H` whose radical consists of the `e`-th powers.

Under these hypotheses let `τ` be a nonzero genuine representation of
`coveredLeviPowerSubgroup B e σ`, on which the lift of `a ^ e I` acts by a
scalar `f a` for every `a`. The theorem states that a character `ω` of the
centre of the ambient extension is compatible with `τ`
(`CentralCharacterCompatible`, through `coveredLeviCenterCharacter`) exactly
when two conditions hold:

* `ω` is genuine, that is, `ω` agrees with `ε` on the coefficients;
* `ω` takes the value `f a` at `scalarPowerLift σ e a` for every `a`.

For the forward direction, genuineness is the Library theorem
`genuine_of_centralCharacterCompatible`. The value at the scalar power lift is
obtained by comparing the two actions on a nonzero vector. For the converse,
`exists_scalar_power_of_mem_center_of_det` shows that a central element `z`
whose determinant is an `e`-th power projects to `b ^ e I` for some `b`. Hence
`z` is a coefficient times `scalarPowerLift σ e b`, and both characters take the
same value on each factor.

`coveredLeviBlockPowerTensor_compatible_iff_scalarPowerLift` specializes this
to the restricted block tensor of irreducible factors, for an identity
comparison cochain. The tensor is nonzero by the Library theorem
`coveredLeviBlockPowerTensor_nontrivial`. If the block lift of `a ^ e I` acts on
`π i` by `b a i`, then a character of the ambient centre is compatible with the
tensor exactly when it is genuine and its value at `scalarPowerLift σ e a` is
`∏ i, b a i` for every `a`.

## Source

Kaplan, Lapid, and Zou describe the centre of the Kazhdan–Patterson cover of
`GL_r` as the preimage of the scalars `λ I` with `λ ^ (r c' - 1)` an `n`-th power
(Lemma 4.1(3), equation (4.3c), printed p. 1062). The subgroup `Z_{β,lrg}` of
block scalars `diag(λ_1 I, ..., λ_k I)` with each `λ_i ^ r_i` an `n`-th power
meets the centre of the Levi cover in the subgroup `Z_{β,sml}` of block scalars
with every `λ_i` an `n`-th power (equation (4.3g), printed p. 1063). A character
of the centre of the cover of `GL_r` is compatible with genuine characters of the
centres of the block covers when it agrees with their product on the small
centre `Z_{r,sml}` of scalars `λ I` with `λ` an `n`-th power (Remark 4.8,
equation (4.7), printed p. 1065).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

This module derives that description for the restricted block tensor of the
Library. The exponent `e` plays the role of `n`, and the lifts
`scalarPowerLift σ e a` are the canonical lifts of the elements `a ^ e I` of
`Z_{r,sml}`. The Library comparison of the ambient centre with the
determinant-power condition replaces equation (4.3g).

The scalar-action formula for the external tensor product is `FiniteTensor.external_apply_of_smul`. [Central characters of tensor products](MetaplecticTensorProductCentralCharacter.md)
