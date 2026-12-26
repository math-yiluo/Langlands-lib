# Frames of the trivial bundle on a test

The group at a geometric mark supplies changes of frame in the
rigidified Picard presentation used with Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §§4.9 and 5.6.

`frameEquiv` identifies its points on a test \(T\) with frames on
the trivial bundle over the test curve. Pullback adjunction first
identifies the points with arrows to the group on the geometric curve,
then with arrows to the original coefficient group. The two maps of
the marked test to the coefficient scheme agree by `testMark_curve`,
so a final pullback adjunction gives the desired frame. Each step
respects multiplication. `frameEquiv_fst` computes the projection
of the frame to the coefficient group.

`framedUnit` equips the trivial torsor with this frame.
`trivialPull` identifies the pullback of the regular action, transported
along the comparison of groups, with the regular action of the target.
`framedUnit_restrict` verifies that this identification respects the
frames after change of test by projecting to the coefficient group.
