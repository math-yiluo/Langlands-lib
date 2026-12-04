# Compatible multisegment characters on scalar powers

This module specializes the scalar-power description of compatible central
characters in `BlockTensorScalarPowers` to the Kazhdan–Patterson covers
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, with
coefficients the `n`-th roots of unity, and then to the cuspidal refinement of
an enumeration of a genuine multisegment. For `a ∈ Fˣ`, `scalarPowerLift (G s) n a`
is the canonical section value at the scalar matrix `a ^ n I`.

## Independence of the comparison cochain

`KPMultisegmentOrdering.IsCompatible` (in `KPMultisegmentProduct`) asks, for a
nonempty enumeration `d`, that some comparison `m` of the block Levi cocycle of
the cuspidal refinement `d.cuspidalShape` with `G r` make `ω` compatible with the
restricted block tensor of the cuspidal factors.
`KPMultisegmentOrdering.isCompatible_iff_of_comparison` shows that one fixed
comparison `m₀` may be used instead. The Library theorem
`coveredLeviPowerTensor_eq` identifies the restricted tensors built from any two
comparisons. The degree-zero alternative of `IsCompatible` is excluded because
`d` has positive length.

## Block scalars

`kpBlockScalar B π a i` is the value of `scalarPowerClassValue` (from
`KPScalarPowerValues`) at `a` and the isomorphism class of the `i`-th factor
`π i`, a genuine representation of the cover of `GL_{B.size i}(F)`. If `π i`
is nonzero and the lift of `a ^ n I` acts on it by a scalar, the value is that
scalar. Otherwise it is zero: a reducible genuine factor need not have a scalar
action, and then the value carries no information about it.
`kpBlockScalar_acts` states that, when `π i` is irreducible, the lift of `a ^ n I`
acts on `π i` by `kpBlockScalar B π a i`. This is `scalarPowerClassValue_acts`.

`kpBlockTensor_compatible_iff_blockScalar` concerns a block shape `B` of a
positive rank `r` with positive length, irreducible genuine factors `π i`, and a
comparison `m` with identity cochain. It assumes that `H` is skew, that the
radical of `H` consists of the `n`-th powers, and that `G r` restricted to the
diagonal torus is `torusPairing H c`. Under these hypotheses a character `ω` of
the centre of the cover of `GL_r(F)` is compatible with the restricted block
tensor exactly when two conditions hold:

* `ω` agrees with `ε` on the coefficients;
* for every `a ∈ Fˣ`, `ω` takes the value `∏ i, kpBlockScalar B π a i` at
  `scalarPowerLift (G r) n a`.

It is `coveredLeviBlockPowerTensor_compatible_iff_scalarPowerLift` with these
block scalars.

## The cuspidal refinement

For an enumeration `d`, `KPMultisegmentOrdering.cuspidalShape_size_eq` records
that the `j`-th block of the cuspidal refinement has the rank of the segment that
contains the `j`-th cuspidal member.
`KPMultisegmentOrdering.kpBlockScalar_cuspidalFactors` states that the block
scalar of the `j`-th cuspidal factor is the scalar value of the corresponding
member class of its segment. Both hold by definition.
`KPMultisegmentOrdering.prod_kpBlockScalar` reindexes the product over the blocks
by `d.cuspidalIndex`, an equivalence with the pairs (segment, member). It
identifies the product with `d.multisegment.scalarProduct a`, the product over
the segments of `segmentScalarProduct a`.

`KPMultisegmentOrdering.isCompatible_iff_scalarProduct` assumes the following:

* `d` has positive length;
* `m₀` is a comparison for the cuspidal refinement with identity cochain;
* `H` is skew and its radical consists of the `n`-th powers;
* for every `s`, `G s` restricted to the diagonal torus is `torusPairing H c`.

Under these hypotheses `d.IsCompatible ω` holds exactly when `ω` agrees with `ε`
on the coefficients and, for every `a ∈ Fˣ`, the value of `ω` at
`scalarPowerLift (G r) n a` is `d.multisegment.scalarProduct a`. The proof
combines the three steps above. The rank `r` is positive because the first block
of the cuspidal refinement has positive size.

## Source

Kaplan, Lapid, and Zou describe the centre of the cover of `GL_r` as the
preimage of the scalars `λ I` with `λ ^ (r c' - 1)` an `n`-th power (Lemma 4.1(3),
equation (4.3c), printed p. 1062). The subgroup `Z_{β,lrg}` of block scalars
`diag(λ_1 I, ..., λ_k I)` with each `λ_i ^ r_i` an `n`-th power meets the centre
of the Levi cover in the subgroup `Z_{β,sml}` of block scalars with every `λ_i`
an `n`-th power (equation (4.3g), printed p. 1063). A character of the centre of
the cover of `GL_r` is compatible with genuine characters of the centres of the
block covers when it agrees with their product on the small centre `Z_{r,sml}`
of scalars `λ I` with `λ` an `n`-th power (Remark 4.8, equation (4.7), printed
p. 1065).
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

The theorem `KPMultisegmentOrdering.isCompatible_iff_scalarProduct` is this
description for the cuspidal refinement of a genuine multisegment, with the
lifts `scalarPowerLift (G r) n a` as the canonical lifts of the elements
`a ^ n I` of `Z_{r,sml}`. It is derived here from the Library's restricted block
tensor and the comparison of the ambient centre with the determinant-power
condition.
