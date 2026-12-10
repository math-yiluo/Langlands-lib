# Composition of framed Harris sublevel lifts

For base morphisms \(R \xrightarrow{c} T \xrightarrow{b} S\) and a
geometric point \(t\) of \(R\), fix a Harris representative at level
\(U\) over \(S\) using the point \((t c)b\). A frame at this point gives
a finer \(V\)-orbit. If this orbit is fixed under the monodromy of \(R\)
after transport along associativity, `directFramedSublevelPointLift`
gives the finer representative over \(R\) using \(c \gg b\).

When the orbit also satisfies the fixedness condition over \(T\),
`framedSublevelPointLift_comp_related` identifies the direct lift
with the pullback along \(c\) of the framed lift along \(b\), up to a
polarized rational isogeny of multiplier one. The isogeny is
`levelDataBaseChangeCompIso` on the polarized object underlying the
level-\(U\) representative. The proof uses
`levelIso_pullbackComp_at_sublevel` to compute its action on the
finer orbit. Applying the two orbit base-change equivalences reduces
the desired equality to `weilAdelicFrameRightOrbitBaseChange_base_comp`
and cancellation of point transport.
