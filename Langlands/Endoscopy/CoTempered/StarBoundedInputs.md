# The induction hypotheses on a degree restriction

The degree ranges in AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Hypotheses 1.10.4 and
5.1.1, are stable under passage to Levi residual groups and the two ordered
twisted factors of an endoscopic splitting, in the sense that their degrees
remain bounded by the ambient degree. This provides a way to use hypotheses
on a bounded range in constructions indexed by all table occurrences.

`StarBoundedInputsStatement` takes any local system and a bound at least
the standard degree of the induction group. If the system satisfies
`PacketInput` at that group, so does `StarBounded.cut` at the same group.
Independently, the analogous implication holds for `TemperedInput`.
The two implications refer to the actual packet, transfer and operator
fields of the restricted assignment.
