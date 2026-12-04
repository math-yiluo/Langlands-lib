# Scalar power values of segment constituents and compatibility on the segment Levi

This module works with the Kazhdan–Patterson covers
`G s = (K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`, with coefficients
the `n`-th roots of unity, local splitting topologies `(D s).topology` and the
faithful coefficient character `ε`. For `a ∈ Fˣ`, `scalarPowerLift (G s) n a` is
the canonical section value at the scalar matrix `a ^ n I`.

An enumeration `d` of a genuine multisegment carries two block shapes of its
degree `r`. The segment shape `d.shape` has one block for each segment, and the
cuspidal refinement `d.cuspidalShape` has one block for each cuspidal member.
`KPMultisegmentOrdering.IsCompatible` (in `KPMultisegmentProduct`) is stated on
the cuspidal refinement. The ordered products `IsSocleProduct` and
`IsCosocleProduct` are metaplectic tensor products on the segment shape. This
module shows that both shapes impose the same condition on a central character
once the segment constituents `Z(Δᵢ)` or `L(Δᵢ)` are placed on the segment shape.
It then deduces that every realization of an ordered product in positive degree
has a compatible central character. The declarations are in the namespace
`Langlands.KazhdanPatterson`.

Several statements share the following hypotheses on the covers:

* a comparison `m` of the block Levi cocycle with the ambient cover whose
  cochain is identically `1`, or, in the cuspidal and multisegment statements,
  the hypothesis `hcmp` that every block shape of every positive rank has
  such a comparison;
* `H` is skew, `H b a = (H a b)⁻¹`;
* `a` pairs trivially with every `b` under `H` exactly when `a` is an `n`-th
  power;
* on the diagonal torus, `G s` is the torus pairing `torusPairing H c`.

## Scalar power values

`kpScalarPowerValue X a` is the value of `scalarPowerClassValue` (from
`KPScalarPowerValues`) at `a` and the isomorphism class of a genuine
representation `X` of `G s`. If `X` is nonzero and the lift of `a ^ n I` acts on
it by a scalar, the value is that scalar. Otherwise it is zero. The block scalars
of the Library module `KPMultisegmentScalarCompatibility` are these values:
`kpBlockScalar_eq_kpScalarPowerValue` states `kpBlockScalar B π a i =
kpScalarPowerValue (π i) a` and holds by definition.

`kpScalarPowerValue_eq_character` states that if `X` is irreducible and the
centre acts on `X` through a character `ω`, then `kpScalarPowerValue X a` is the
value of `ω` at `scalarPowerLift (G s) n a`. An irreducible representation is
nonzero, so this is `scalarPowerClassValue_eq` applied to the scalar action of
the central element `scalarPowerLift (G s) n a`.

## The segment Levi

Let `Δ` be a segment (`KPSegment`) whose base is irreducible. Its members are
then irreducible by the Library theorem `KPSegment.member_isIrreducible`.
`Δ.factors` lists the members in ascending order and `Δ.factorsDown` in
descending order, both on the block shape `Δ.shape`.

* `KPCuspidalSegment.segmentScalarProduct_eq_prod_kpBlockScalar`: for a cuspidal
  segment, `segmentScalarProduct a Δ` (from `KPMultisegmentPrecedenceOrder`) is
  the product of the block scalars of the ascending members. It holds by
  definition.
* `KPSegment.prod_kpBlockScalar_factorsDown`: the product of the block scalars
  of the descending members equals that of the ascending members. The `i`-th
  descending member is the member with index `Δ.length - 1 - i`, so the two
  products differ by the reversal `Fin.revPerm` of the index set.
* `KPSegment.compatible_factorsDown_iff`: given a comparison `m` with identity
  cochain, a character `ω` of the centre of `G Δ.degree` is compatible
  (`CentralCharacterCompatible`) with the restricted block tensor of the
  descending members exactly when it is compatible with that of the ascending
  members. By `kpBlockTensor_compatible_iff_blockScalar` each side says that
  `ω` agrees with `ε` on the coefficients and takes the product of the block
  scalars at every lift `scalarPowerLift (G Δ.degree) n a`. The two products are
  equal by the previous item.
* `KPSegment.character_eq_prod_kpBlockScalar`: let `τ` be a metaplectic tensor
  product of the ascending members at `ω` (`IsGenuineMetaplecticTensorProduct`),
  built with a comparison `m'`. Then the value of `ω` at
  `scalarPowerLift (G Δ.degree) n a` is the product of the block scalars of the
  members. The Library theorem `isGenuineMetaplecticTensorProduct_iff_of_comparison`
  moves `τ` to the comparison `m` with identity cochain. There
  `centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct` makes `ω`
  compatible with the restricted block tensor, and
  `kpBlockTensor_compatible_iff_blockScalar` reads off the value.
* `KPSegment.kpScalarPowerValue_of_socle`: if `Z` is a representation
  `Z(Δ)_ω` (`IsKPSegmentSocle`), then `kpScalarPowerValue Z a` is the product of
  the block scalars of the members. The definition of `Z(Δ)_ω` provides a
  metaplectic tensor product `τ` at `ω` and an injective intertwining map from the
  irreducible `Z` into the normalized induction of `τ`.
  `kpInduced_hasCentralCharacter` (in `KPMultisegmentProductCentralCharacter`)
  makes the centre act on the induction through `ω`, and
  `HasScalarCharacter.of_injective` passes this action to `Z`. Then
  `kpScalarPowerValue_eq_character` and the previous item give the value.
* `KPSegment.kpScalarPowerValue_of_head`: the same statement for a
  representation `L(Δ)_ω` (`IsKPSegmentHead`). Here the quotient map from the
  induction onto `L` passes the action, through `HasScalarCharacter.of_surjective`.

## Cuspidal segments

For a cuspidal segment `Δ` (`KPCuspidalSegment`), the base of `Δ.val` is
irreducible by definition.

* `KPCuspidalSegment.socle_isIrreducible` and
  `KPCuspidalSegment.head_isIrreducible`: representations `Z(Δ)_ω` and `L(Δ)_ω`
  are irreducible. Irreducibility is part of `IsIrreducibleSocle` and
  `IsIrreducibleHead`.
* `KPCuspidalSegment.kpScalarPowerValue_of_socle` and
  `KPCuspidalSegment.kpScalarPowerValue_of_head`: under `hcmp` and the
  hypotheses on `H` and the torus, `kpScalarPowerValue Z a` and
  `kpScalarPowerValue L a` equal `segmentScalarProduct a Δ`. They apply the
  segment statements above to `Δ.val` with a comparison supplied by `hcmp` for
  `Δ.val.shape`.

## Multisegments

Let `d` be an enumeration of a genuine multisegment of degree `r`
(`KPMultisegmentOrdering`), and let `π i` be genuine representations of the
blocks of the segment shape `d.shape`.

* `KPMultisegmentOrdering.pos_of_length_pos`: a nonempty enumeration has positive
  degree. The first block has positive size, and the block sizes sum to `r`.
* `KPMultisegmentOrdering.prod_kpBlockScalar_shape`: if
  `kpScalarPowerValue (π i) a = segmentScalarProduct a (d.segments i)` for
  every `i` and `a`, then the product of the block scalars of `π` is
  `d.multisegment.scalarProduct a`, the product of the segment scalar products
  over the multisegment.
* `KPMultisegmentOrdering.coarse_compatible_iff_isCompatible`: let `d` be
  nonempty, let the `π i` be irreducible with the scalar values of the previous
  item, and let `m` and `m₀` be comparisons with identity cochain for the
  segment shape and the cuspidal refinement. Then `ω` is compatible with the
  restricted block tensor of `π` on the segment shape exactly when
  `d.IsCompatible ω`. Both sides are rewritten as scalar conditions:
  `kpBlockTensor_compatible_iff_blockScalar` on the segment shape and the
  Library theorem `KPMultisegmentOrdering.isCompatible_iff_scalarProduct` on the
  cuspidal refinement. The previous item identifies the two products.
* `KPMultisegmentOrdering.isCompatible_of_coarse_tensor`: with the same
  hypotheses, if some metaplectic tensor product of `π` at `ω` on the segment
  shape exists, built with any comparison, then `d.IsCompatible ω`. The tensor
  product is moved to `m` by `isGenuineMetaplecticTensorProduct_iff_of_comparison`,
  and `centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct` gives the
  left side of the previous item.
* `KPMultisegmentOrdering.IsSocleProduct.isCompatible`: assume `hcmp`, the
  hypotheses on `H` and the torus, and `0 < r`. If `P` realizes the ordered
  product of the representations `Z(Δᵢ)` along `d` at `ω` (`IsSocleProduct`),
  then `d.IsCompatible ω`. In positive length each factor `π i` is a
  representation `Z(Δᵢ)_ωᵢ` for some `ωᵢ`. It is irreducible and has the scalar
  values `segmentScalarProduct a (d.segments i)` by the cuspidal statements, so
  the previous item applies. Length zero is excluded because the degrees of the
  segments sum to `r > 0`.
* `KPMultisegmentOrdering.IsCosocleProduct.isCompatible`: the same statement for
  the ordered product of the representations `L(Δᵢ)` (`IsCosocleProduct`).
* `KPMultisegmentOrdering.exists_detTwist_of_isCompatible`: if `d` is nonempty
  and `ω` and `ω'` are both compatible with `d`, then there is `χ : Fˣ →* ℂˣ`
  with `χ a ^ n = 1` for all `a` and
  `kpDeterminantTwistedCentralCharacter ω χ = ω'`. By
  `isCompatible_iff_scalarProduct`, both characters agree with `ε` on the
  coefficients and take the value `d.multisegment.scalarProduct b` at every lift
  `scalarPowerLift (G r) n b`. The Library theorem
  `exists_kpDeterminantTwist_of_smallCenter_agreement` (in
  `KPMultisegmentDeterminantTwist`), for the cuspidal refinement, reduces the
  claim to agreement on central elements `z` of the determinant-power Levi
  preimage. Such a `z` has a determinant that is an `n`-th power
  (`powerLeviPreimage_le_determinantPowerPreimage`). So
  `exists_scalar_power_of_mem_center_of_det` writes `z` as a coefficient times
  `scalarPowerLift (G r) n b`, and the two characters agree on both factors.

## Source

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), 1041–1087.

* Remark 4.8, equation (4.7), printed p. 1065: a character `ω` of `Z(G_r)` is
  compatible with genuine characters `ω_1, …, ω_k` of the centres of the block
  covers when it agrees with their product on the small centre `Z_{r,sml}`. The
  lifts `scalarPowerLift (G r) n a` are the canonical lifts of the elements
  `a ^ n I` of `Z_{r,sml}`, and the scalar conditions above are this agreement.
* Remark 4.4, printed p. 1064: up to isomorphism, a twist `π · ω` depends only on
  the restriction of `ω` to `Z(G_r)/Z_{r,sml}`.
  `exists_detTwist_of_isCompatible` is the corresponding statement that two
  characters with the same values on the small centre differ by a determinant
  twist of order dividing `n`.
* §5.2, printed p. 1069: the Bernstein–Zelevinsky product
  `(π_1 × ⋯ × π_k)_ω` is the normalized induction of the metaplectic tensor
  product `(π_1 ⊗ ⋯ ⊗ π_k)_ω`, for `ω` compatible with the central characters of
  the `π_i`.
* Definition 7.1 and Proposition 7.2, printed p. 1082: for a segment
  `Δ = [a, b]_ρ` and a compatible `ω`, `Π(Δ)_ω` is the product of the members in
  ascending order and `←Π(Δ)_ω` in descending order. `Z(Δ)_ω` is the socle and
  `L(Δ)_ω` the cosocle of `Π(Δ)_ω`. The paper uses the same compatible `ω` for
  both orders. `KPSegment.compatible_factorsDown_iff` shows that compatibility
  with the restricted block tensor does not depend on the order.
* Theorem 7.5, printed p. 1084: `ζ(m)_ω = (Z(Δ_1) × ⋯ × Z(Δ_k))_ω` and
  `λ(m)_ω = (L(Δ_1) × ⋯ × L(Δ_k))_ω` for a compatible character `ω` of
  `Z(G_{deg m})`. `IsSocleProduct.isCompatible` and
  `IsCosocleProduct.isCompatible` show that the character of any realization of
  these products is compatible in the sense of `IsCompatible`, which is stated
  on the cuspidal members.

[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
