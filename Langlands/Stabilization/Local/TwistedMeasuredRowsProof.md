# Measured stable rows in the ambient transfer sum

The theorem `twistedMeasuredRows` uses the prescribed inclusion at each
ambient parameter. Transport by the ambient identification reduces the
problem to the root of its measured tree. The uniqueness part of
`twistedSubtraction` identifies all constructions on this tree.
`twistedStableComparison` computes its stable row on the image of every
ordinary test class. Surjectivity of this map on test classes proves
uniqueness of the row by evaluation on a lift. The root also inherits
the compact bound of `twistedSubtraction`.

Use the ambient Haar line for the test and the dual Levi Haar line
for the distribution, in the transfer coordinates fixed by the datum.
In the formula of Mœglin–Waldspurger II.1.12 (vol. 1, pp. 229–230)
and VIII.3.9 (vol. 2,
pp. 968–969), evaluate the sum of dual transfers at a stable geometric
distribution. Each extension of a row used in `AmbientTransfers.individual`
agrees with that row on the submodule. Since every listed parameter
\(j\) is elliptic, `endoscopicFactor` gives the Levi center index
`matrixCenterIndex e.datum` divided by the ambient center index
`matrixCenterIndex (A.E.entry j).datum`, both viewed in \(\mathbb C\).

For a fixed test, take the union of the compact bounds for its
transfers. The parameter set is finite. A carrying set disjoint from the
twisted conjugacy saturation of the union misses every individual
saturation, so every summand vanishes. This last argument uses the
measured input hypotheses also for distributions beyond the regular
locus of the comparison in VIII.3.9.
