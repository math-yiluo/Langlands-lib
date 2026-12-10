# The real input to the regular Lefschetz trace comparison

`HasRegularLefschetzRealInput` records the real hypotheses of
`CMHarrisKottwitzRegularSupportLefschetzAutomorphicTraceStatement`. It specifies
a central character of the coefficient, a Haar measure on the norm-one group,
a nonempty finite family of test functions, and a positive denominator.
The average has the prescribed stable orbital values on the regular semisimple
locus and the Euler–Poincaré trace divided by this denominator on real
representations with the inverse central character.

The regular packet tests give this input by taking Haar measure and the
denominator equal to the packet size times the component count. The index
tests give it by taking the second test function as a singleton family and the
denominator equal to the positive rank. Regular semisimple points are
semisimple. Applying the index test's stable formula at those points gives its
value assertions for every choice of stable-class measures.

Kottwitz uses the real trace in the comparison following (5.4) in
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. **108** (1992), §5. The two forms of the real input are
`HarrisKottwitzRegularRealTestsStatement` and
`HarrisKottwitzIndexRealTestsStatement`.
