# Reduction of cuspidal uniqueness to imaginary disjointness

`CuspidalInductionSummands.conjugate_of_imaginary_disjointness` derives the
uniqueness assertion for complex cuspidal data from
`ImaginaryCuspidalDisjointnessStatement`. This is a reduction of the uniqueness
problem of Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.14(b), printed pp. 419–420, to a Hilbert formulation of the
conjugacy conclusion of Knapp–Zuckerman, *Classification of irreducible
tempered representations of semisimple groups*, Part II (1982), Theorem 14.1,
printed p. 483.

The full principal series may use a different parabolic pair from the original
data. `fullCoefficientEquiv` identifies the two zero Levis by the identity on
ambient elements. Pulling back the discrete coefficient along its inverse
preserves cuspidality and the discrete-series property by transport through
the common ambient algebra. The isometry of coefficients supplied by the
induction stages identifies the resulting induction with the chosen full model
at every imaginary deformation.

For each deformation, `deformed_common_source` produces an irreducible source
for the two full inductions. Transport its injections to the pulled-back models
and apply the assumed disjointness. By
`isKConjugateCuspidalData_of_imaginaryDeformation` the resulting conjugacies
give conjugacy for the full complex exponents. The split parts agree with the
original ones, so their centralizers agree as well. The exponent restriction
and the identity on zero Levi elements then give the desired conjugacy of the
original data.
