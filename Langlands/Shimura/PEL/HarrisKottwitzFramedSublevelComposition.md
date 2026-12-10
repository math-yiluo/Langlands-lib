# Pullback composition on finer Harris level orbits

A representative at level \(U\) determines a polarized abelian scheme
over the original base. The direct and successive pullbacks of this
object are canonically isomorphic with polarization multiplier one,
as in `levelDataBaseChangeCompIso` and `levelDataBaseChange_comp_multiple`.
`levelIsoPullbackCompAtSublevel` applies this comparison to fixed
level-\(V\) orbits over the final base, for any Harris level \(V\).
In particular, \(V\) may be a finer level whose orbit is fixed only
after base change.

`levelIso_pullbackComp_at_sublevel` identifies the resulting equivalence
on each orbit with `weilAdelicLevelBaseChangeComp`. As in
`levelIso_pullbackComp`, the proof reduces equality of fixed orbits
to equality of the equivariant maps on frames. On a frame the isogeny
acts by the rational Tate map of the abelian scheme pullback isomorphism,
which is the frame comparison in `weilAdelicFrameBaseChangeComp_apply`.
