# Pullback of a Harris Tate frame

`cmFieldPulledFrame` starts with a polarized object and an adelic frame over
the geometric point of a morphism from an algebraically closed field spectrum.
It pulls back the polarized object using the chosen dual evaluation data.
The frame at the identity of the field spectrum is the inverse image of
the source frame under `weilAdelicFrameBaseChange`. This construction gives a
single object and frame for all levels.

`levelDataBaseChange_orbit_of_frame` computes the actual level orbit on
pullback. The orbit equivalence in the definition of `levelDataBaseChange`
takes the orbit of the chosen frame to the orbit of its inverse image.
`classTowerBaseChangeAlong_field_frame` applies this formula to the
representative given by `classTowerBaseChangeAlong_classOf`. The pulled
representative and the representative from `cmFieldFrameLevelData` have the
same underlying object and the same orbit, so their normalized classes agree.

`cmFieldPulledFrame_translate` transports the original Harris adelic element
to the source similitude group and applies
`weilAdelicFrameBaseChange_right`. The inverse frame comparison therefore
commutes with right translation by that element.
