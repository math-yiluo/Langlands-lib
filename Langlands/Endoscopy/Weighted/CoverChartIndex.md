# The finite index test on a centralizer chart

This specializes the covering measure comparison for the descent in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4. For one twist, a rational class and a refined transporter, `ClassChart.units` obtains the largest compact subgroups of both stabilizers from the regular torus descriptions. The choices use existence of standard orbits independently of the quotient measures to be tested.

`originalIndex` uses the original integral subgroup translated by the representative of this refined class. `refinedIndex` multiplies the covering stabilizer index by the number of covering unit orbits in that original integral orbit. Neither index depends on the face.

For `NormalizedAt.compact_iff`, the arrangement yields normality of the covering image. The defining level equalities identify the covering integral subgroup with the inverse image of the original one. Projection of the Lie orbit and the class lifts give the chart stabilizer equation. With the original stabilizer normalized on its largest compact subgroup, `StabilizerUnits.compact_iff` therefore applies to the product normalization at the representative.

`NormalizedAt.standard_iff` transports the test to the measures on any face. Surjectivity of the refinement index accounts for every covering label. The result characterizes standardness by arithmetic equalities, without presupposing those equalities.
