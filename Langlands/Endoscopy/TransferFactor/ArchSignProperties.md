# The sign pairing and two selectors

The archimedean pairings in Langlands–Shelstad (1987), §§3.2 and 3.4, use
`HasSignValue` from `ArchFactors`. The first two lemmas show that the selectors
`deltaI` and `deltaIIIOne` satisfy their value predicates whenever
witnesses exist. For the second term, the sign pairing is the inverse
of the selected value.

With `Fact TorusDualityStatement`, `signDuality` and `signDescent` extract the
pairing and its compatibility with morphisms. Evaluating the component group
isomorphism on the given fixed dual point and cohomology class gives the unique
value of the sign pairing. For each term the prescribed class and dual point
then yield a witness for the selector. This is conditional on the geometric
and cocycle data in the respective existence lemmas.
