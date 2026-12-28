# Lie measures at repeated lifts

This is a sufficient geometric criterion for comparing the Haar
normalizations in the recursion of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§4.4, 5.3–5.4 and 6.3.

A `ProductRow` realizes the class stabilizers of one ordinary Lie row
by the points of a torus \(T\) and induces their measures from \(dt\).
For each surviving twist \(y\), one refined class determines the
central torus \(Z_y\) and the upper stabilizer \(W_y\). The required
`TorusProductHaar` supplies a local Haar comparison from the product
of these two tori to \(T\), with a return map up to a prime-to-residue-
characteristic power.

`ProductRow.positive` computes the positive mass at each class.
By transport to \(T\) and the product comparison it is
\(1/(c(Z_y)c(W_y))\) for **every** \(y\). Thus the individual values
are constant for this row. Since there is a surviving twist, they agree
with their average. `factor_positive` identifies that average with
the product of the original positive mass and the multiplier of the
group expansion.

`TowerLink` relates two stable evaluations through their roots and
child indices. At related ordinary rows it supplies product data on
each side, a class bijection and vertex charts. If the original group
positive masses agree, `volumeChartOfPositive` converts the two mass
computations to the volumes required by `VolumeTransport`.
`ProductLink.haar` performs this construction on the nonzero terms
of a determinant and center preserving Levi bijection. The local
isogenies and the geometric charts are hypotheses of this criterion.
