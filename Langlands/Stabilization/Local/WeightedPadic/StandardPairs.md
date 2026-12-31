# Standard pairs and the common regular set

`RationalChambers.standardPairs` assumes `StandardIntertwiningStatement` and
constructs `HasStandardPairs` at any level inside the common compact subgroup.
`FixedBlock.exists_euclidean` supplies the base and target coordinates. The
inclusion, origin and compact subgroup conditions identify the common Levi
in both orders. One instance of simultaneous flatness gives flatness at the
prescribed level by `FlatLevel.of_le_compact`. Choose quotient measures and
relative continued operators in both directions using the same coordinate
maps. Each regular locus is open dense by the continuation hypothesis.

The simultaneous regular locus is their finite intersection, open by
finiteness and dense by the Baire property of the compact Hausdorff torus.
The embedding of the Levi is independent of the chamber, so the support
condition and `RationalChambers.relative` imply that ambient translation
fixes each Laurent sum. This preserves denominator nonvanishing and
invertibility, hence preserves the simultaneous locus. The coordinate space
at an extraneous index uses the base chamber for convenience and the
operators there are zero. The two Laurent fields for the weight are set to
zero at this stage and are immaterial to `HasStandardPairs`.

`HasStandardPairs.regularData` also assumes `ChamberWallStatement`. Both maps
are invertible at the auxiliary origin, so their composite is a unit. Each
shifted phase is a constant times the exponential of a continuous linear
functional times the imaginary unit. Thus the numerator and denominator are
smooth in the auxiliary variable. By continuity the denominator remains
nonzero near zero, so the quotient is smooth there. Finiteness of the
chamber set gives the joint neighborhood. The wall identities are exactly
the remaining condition supplied by the wall hypothesis.
