# The crystalline component of a fixed point

`fixedPointDieudonne` uses the primitive finite realization and its coherent
dual as in `CrystalPeriod.traitPrimitivePoint`. The extension
`fixedPointExtension` uses `traitCMTriple_period` to express the test field
at the geometric period. Thus the crystalline comparison uses the coefficient
field of the local test and the period of `fixedPointVirtualDatum`.

For a fixed tuple the `comparison` field of `traitTestFrame` supplies a
virtual frame. The endomorphism it uses agrees with the virtual Frobenius
by `traitVirtualTwist_frobenius`. The lemma `matchesAtP_of_frame` therefore
gives matching for any twisted conjugate of the primitive point.

`fixedPoint_matchesAtP` applies this to a point in a regular fibre. The
fibre equality gives equivalence with the chosen representative by
`fixedPointRegularIndex_eq_iff`. Its third component is exactly the twisted
conjugacy required in the tuple comparison. The polarization change is one.
