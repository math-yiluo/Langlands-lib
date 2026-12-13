# Twisted conjugation boxes

`exists_similitudeBoxTest` combines the constant weights of `SimilitudeOrbitalWeights`
for finitely many sections of the rational twisted orbits. This is a local
construction for the individual orbital values in `SimilitudeStabilizingBumps`.
The twisted conjugates by a compact open set of conjugators form a box. Each
box is assumed compact open, and the union of the sections meets each orbit
in at most one point, belonging to only one section.

The test is a sum of weighted box indicators. On an orbit through a section
point, separation removes all other sections. Two conjugators give the same
point just when they have the same image in the left quotient by the twisted
centralizer. Thus the remaining indicator pulls back from exactly the image
of the chosen set of conjugators in the quotient. Constancy of the centralizer
on the section allows a single weight there. Conjugation invariance extends
the computed value to the whole orbit. On any orbit missing the sections the
test vanishes identically, and its topological support lies in the finite
union of the boxes because that union is closed.
