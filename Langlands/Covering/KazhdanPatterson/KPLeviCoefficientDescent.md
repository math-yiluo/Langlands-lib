# Descent of the two Levi coefficients

Mezo, *Comparisons of general linear groups and their metaplectic coverings I*, §9,
(29) and (30), pp. 132 and 134, expresses a geometric coefficient as a support
factor times a unipotent coefficient for a centralizer. The proof of Theorem A(ii)
in part II, p. 571, uses this descent for the power comparison.

`KPTraceCoverData.CoefficientDescent` is a conditional formulation for one fixed
block shape, set of places and pair of functions on rational Levi conjugacy classes.
The support factor is `CoefficientSupport`, using block primarity and local integral
conjugacy of the semisimple part. The functions `u` and `v` take a subgroup and a
rational unipotent orbit. In the two descent equations their subgroup arguments are
the block norm-one centralizers downstairs and upstairs respectively. For supported
semisimple elements the data also include finite quotient volume formulas for the
two identity-orbit terms at the linear centralizer and its full preimage.

`CoefficientDescent.compare` gives $a([x])=b([x^n])$ for a primary block tuple
under $1<r$, Mezo's Assumption 1 and `NontrivialComparison`. This last hypothesis
compares `u` and `v` on the supported nonidentity unipotent orbits at a linear
centralizer and its preimage. Indeed the support conditions agree by
`coefficientSupport_pow_iff`. On that support the covering centralizer at the power
is the preimage by `coefficientCentralizer_pow`, and the unipotent orbit stays the
same by `unipotentOrbit_pow`. The singleton identity orbit is equivalent to the
element being its own semisimple part, by Jordan factorization and cancellation
in the Levi. In this case `coefficientVolumes_eq` proves equality. The remaining
case uses `NontrivialComparison`.

`SplitLeviTerm.of_descent` supplies the two primarity conditions and the coefficient
identity in `SplitLeviTerm`. Nonvanishing forces support by the descent equations,
so the orbital matching and compact characteristic polynomial bounds are needed
only on support with nonzero descended linear coefficient. Those orbital inputs,
the descent and volume formulas and the nonidentity unipotent comparison remain
hypotheses.
