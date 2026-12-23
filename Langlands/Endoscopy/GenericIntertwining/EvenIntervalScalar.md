# One general linear scalar in even orthogonal coordinates

`EvenIntervalScalarStatement` gives the matrix calculation used in the p-adic central character comparison of AGIKMS v3, §1.7 and Appendix A.6, Lemma A.6.1. The archimedean treatment is separate.

The hypotheses on matrix entries are the scalar specializations of the product maps in `ClassicalInducingModel` and `FullOrthogonalLeviParameter`. In a block flag take the identity of the smaller orthogonal group and minus the identity on one general linear interval. In a wing take minus the identity on one interval of the finished cuts. Each matrix is the even orthogonal torus evaluated at minus one on the sum of the corresponding axes, before changing to splitting coordinates.

The last assertion applies to every such diagonal. After extending scalars and passing to the basis of any square root of the discriminant, the matrix is the torus value for any coordinatewise choice of signs on the original cocharacter. This follows because an exponent and its negative give the same power of minus one. In particular the diagonal is scalar on the final binary plane, which is the only plane mixed by the basis change.
