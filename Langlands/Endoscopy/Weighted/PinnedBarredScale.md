# Barred faces with transported torus measures

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4 and §§5.3–5.4, transports measures on maximal tori through the centralizer cover before comparing the ordinary Lie sums. This module gives a conditional comparison for the transferred sum allowing a nonunit compact volume on that cover.

At a refined label \(c\), let \(v(c)\) be the ratio `ClassChart.unitMass` of the refined and original indices. `NormalizedAt.face_mass` proves that \(v(c)>0\) and that dividing the face stabilizer measure by \(v(c)\) gives compact mass one. First the covering mass formula supplies this normalization for the ambient orbit. The cell comparison identifies its stabilizer measure with the image of the face stabilizer measure. Pulling the rescaled measure back along the inverse stabilizer isomorphism gives the assertion for every face.

For the pinned transfer, `BarredFaces.coveringMass` evaluates this ratio using the combined presentation. `MassCharts` requires the corresponding barred stabilizers to have these compact masses on contributing faces, and requires charts matching the lattice, point, real volume and parabolic vertices. It makes no assumption on the quotient measures beyond the compatibility built into the Lie rows.

`MassCharts.measured` obtains right invariance from reductivity of the cell Levi. It applies `VertexChart.matchedCoordinates` with the class equivalence from the ordinary origin and the computed masses. `Transfer.matched_groups` then applies the barred row comparison to all surviving twists. The result is the grouping of the transfer terms by the given barred rows. The construction of the barred tori with the prescribed masses and of the geometric charts remains a hypothesis.
