# Normalized extension and connected character sum

`tableMultiplicity` applies `principalRealization` to the table
extension. The resulting operator fixes the specified nonzero Whittaker
functional. General linear multiplicity one implies it fixes every
Whittaker functional, giving `UnitWhittakerAction` with scalar one.
`twistedNorm` now gives the regular limit and a coefficient of norm
\(d\) from the twisted germ and compact tests.

Temperedness makes the Arthur element zero. In the connected value of
ECR1 every pairing weight is then one, so the occurrence equivalence
preserves this value. Restricting the matching relation to the projected
principal tests gives ECR1 at the chosen full packet. `principalReads`
supplies the restriction formula on each fiber of its connected labels.
Summing over the fibers cancels the inverse component index, identifying
the connected value with the sum of the actual connected character
distributions. Together with the twisted trace equality this gives
`PrincipalTests.Realizes`.

The table projection is the identity outside the full even orthogonal
row and the outer average there. The stated compatibility therefore
allows `principalMultiplicity` to be applied on the given charts. Its
conclusion at the chosen regular orbit gives the three assertions.
