# The top co-tempered step from projected orbital rows

This internal application combines the [bounded induction](LocalAubertOrbitalRange.md)
with [comparisons on generating tests](LocalAubertTwistProjection.md) for
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §1.6 (pp. 21–22),
Hypothesis 1.10.4 and Theorem 1.10.5 (pp. 32–33), Hypothesis 5.1.1 (p. 97)
and Theorem 5.4.1 (pp. 102–103).

`ProjectedTarget` fixes an atlas realizing the given transfer table with
coverage of all ordered choices at the co-tempered parameters of the target
index. For each such parameter a geometric witness uses the common Aubert
family. Each further choice must extend to a system of compatible ordered
cuts. At each changed entry of the exchanged tempered parameter the input
is a chart on the atlas and a `TwistProjection`. In particular, it includes
the measured determinant transports, projection and orbital comparisons,
and stable classes on generating tests. No new packet character equations
are required for these entries.

`ProjectedTarget.links` applies the projections and simultaneous transfer
to supply the principal links. `ProjectedRows.orbitalRows` uses the original
tempered range to deduce the changed identities. The same geometric witness
at the target also supplies the target part of `StageGeometry`, since
restriction to the current degree preserves the family. The extra geometry
is confined to parameters that are both tempered and co-tempered at other
indices with the same extension and no larger degree. Product tests at the
overlap give the required support spans by [LocalReferenceProducts](LocalReferenceProducts.md).

`PadicCoPrinciples.projectedAtTop` applies this construction after the early
hypotheses in `orbitalAtTop`. It returns the lower conclusions, restricted
comparison, proper Levi packets and the joint orbital and scalar stage at
the given index. This still requires the row principles and `BeforeCo`.
The pairings, generator supplements, product tests, geometry, atlas and
projection data, assignment outside the overlap and scalar towers are
explicit auxiliary inputs, which may use the two early hypotheses.
