# Framed sublevel lifting for Harris CM representatives

`framedSublevelPointLift` gives the representative underlying the pointed
sublevel construction of `classTowerBaseChangeAlong_exists_sublevel`. Given a
morphism of bases with compatible geometric points, start with a polarized
representative at level \(U\) and a Tate frame at the source representative's
geometric point. If the image of the new fundamental group fixes the raw
\(U'\)-orbit of the frame, its inverse image under the base-change orbit
equivalence gives a level structure on the pulled polarized object.

The fixedness proof uses `RightOrbit.map_smul` and monodromy equivariance of
`weilAdelicFrameBaseChange`. The orbit in `framedSublevelPointLift_orbit` is
the raw \(U'\)-orbit of the inverse image of the chosen frame under this
frame equivalence.

If the original \(U\)-orbit contains the frame and \(U'\subseteq U\), then
`framedSublevelPointLift_forget` gives equality of representatives after
forgetting to level \(U\). Both representatives have the pulled polarized
object. Their orbits agree by `levelDataBaseChange_orbit_of_frame` and the
identity transporter for the subgroup inclusion.
