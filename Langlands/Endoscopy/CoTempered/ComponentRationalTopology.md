# Topology of a matched rational terminal family

`FaceTopology` collects the topological conditions on the ambient group
and parabolic family used for the fixed cells of the terminal comparison.
The ambient group is second countable. At each removed face the parabolic
is closed with compact left quotient, the Levi projection is continuous,
and every compact subset of the radical lies in a compact subgroup.

`FaceTopology.transport` carries these properties along a family chart.
For the quotients it uses the homeomorphism induced by the ambient
isomorphism. For the radical it pulls a compact set back through the
restricted equivalence and takes the image of a containing compact
subgroup. The projection comparison transports continuity.

`rationalFaceTopology` uses the standard rational parabolic results,
including compactness of the dynamic parabolic quotient, at the complement
of each removed face. `RationalRealization.Matches.faceTopology` then
applies transport. This is an internal step in the character comparison
for AGIKMS Proposition B.3.2(2a) using §§B.4–B.5.
