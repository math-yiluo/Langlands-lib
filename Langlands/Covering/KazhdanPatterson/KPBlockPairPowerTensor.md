# The power tensor of two blocks inside a uniform metaplectic tensor

Setting: `F` is a nonarchimedean local field, `n` a natural number with `(n : F) ≠ 0`, and
every `n`-th root of unity `a` satisfies `a ^ n = 1` (`hA`). The covers are
`G k = (K k).pointwiseMul (determinantTwist H c)` of `GL_k(F)`, with splitting data `D k`
and a faithful coefficient character `ε`. `B` is the uniform shape `(r, …, r)` of `GL_{tr}`
with `t` blocks (`0 < r`, `0 < t`) and `B₂` the two-block shape `BlockShape.ofPair r r` of
`GL_s` with `r + r = s`. `m` and `m₂` are maps of extensions from `blockLeviCocycle` of `B`
and of `B₂` (block cocycles `K (size i)`) to `G (tr)` and `G s`, over the identity of the
coefficients and the Levi embeddings.

## The theorem

`exists_blockPairPowerTensor_intertwining` assumes:

- `π i` are genuine smooth representations of the block covers `G r`, and `τ` is a
  metaplectic tensor product of the `π i` for `m` and a central character `ω`
  (`IsGenuineMetaplecticTensorProduct`);
- `a ≠ b` are two blocks of `B`;
- `ι` is a group homomorphism from the covered Levi `leviPreimage B₂ (G s)` to
  `leviPreimage B (G (tr))` such that, for every `x` in the preimage
  `determinantPowerPreimage (G r) n` of the matrices with `n`-th power determinant, `ι`
  sends the image of `x` under the inclusion of block `0` (resp. `1`) of `B₂`
  (`coveredLeviBlockInclusion` for `m₂`) to the image of `x` under the inclusion of block
  `a` (resp. `b`) of `B` (for `m`).

The conclusion: some nonzero intertwiner goes from the power tensor
`coveredLeviBlockPowerTensor` of `B₂` for `m₂` and the pair `(π a, π b)` (`blockPairFamily`)
to the representation `τ ∘ ι` restricted to the determinant-power subgroup
`coveredLeviPowerSubgroup B₂ n (G s)`.

## Proof

Let `f` be the nonzero intertwiner from the power tensor of the `π i` to the restriction of
`τ` that witnesses the tensor product. Its domain is the tensor product of the `π i`, so `f`
is nonzero on some pure tensor `⊗ w i`. The map sought is `f ∘ Φ`, where `Φ` is
`FiniteTensor.pairSlotMap` (module `PairSlotMap`): it puts the two factors in slots `a` and
`b` and keeps `w i` in the other slots. At the pure tensor `w a ⊗ w b` the map takes the
value `f (⊗ w i) ≠ 0`.

For equivariance, every element of the determinant-power subgroup of the covered Levi of
`B₂` is the image of a tuple `y` of determinant-power block elements under the Library's
power presentation `localAmbientPowerPresentation`. Write `y` as the product of its two
single-block tuples. By `coveredLeviPowerEquiv_projection_mulSingle`, the image is
`incl₀(y 0) · incl₁(y 1)`. The hypotheses on `ι` carry it to `incl_a(y 0) · incl_b(y 1)`,
which is the image of the tuple `ye` with `y 0` in block `a`, `y 1` in block `b` and `1`
elsewhere. On both power tensors these elements act by the external tensor of the block
actions (`coveredLeviBlockPowerTensor_apply`). `FiniteTensor.pairSlotMap_comp` gives
`Φ ∘ (action of y) = (action of ye) ∘ Φ`, because `ye` is trivial outside `a` and `b`.
Equivariance of `f` concludes.

## Origin

This is an internal step, not a statement of Kaplan, Lapid and Zou (doi:10.1090/ert/659).
The block inclusions are those of their §4.2. Holding the other factors fixed restricts a
metaplectic tensor product on a covered Levi to a pair of adjacent blocks. This is the first
step in realizing the two-cuspidal product of their Proposition 6.10(2) on the cover of a
merged block, which the segment formulas of their Proposition 7.2 use.
