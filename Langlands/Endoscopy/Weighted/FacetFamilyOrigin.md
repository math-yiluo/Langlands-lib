# Hyperspecial tests for an integral Lie family

`TestPinning.familyOrigin` constructs an origin for an integral
`LocalLieFamily` using the family's original ambient pinning. It assumes
that the finite field \(k\) has the cardinality of the residue field,
that `WaldspurgerGood N (ringChar k)` holds and that the rank of the
character lattice is at most \(N\). The same origin, finite grade at
zero and grid work for all regular parameters and classes of the family.
At each such class the constant function one on this grade inflates
to the unit test on the class's stabilizer quotient, viewed in
\(\mathbb C\).

## The quotient test

For any `TestPinning.Origin`, `Origin.familyTest` inflates a complex
function on the grade at position and depth zero. It then uses
`ActionOrbital.orbitFunction` on the stabilizer quotient associated
to the chosen parameter and class in `U.family.data`. In particular,
the group action, point and stabilizer are those of the family.

Let \(x\) be that point and \(g\) a representative of a left coset.
Under the rank, prime and integral pinning assumptions,
`Origin.familyTest_mk` evaluates the function by testing
\(g^{-1}\cdot x\) for membership in the integral model Lie lattice.
Outside this lattice it gives zero. Inside the lattice it applies
the grade function to `TestPinning.integralReduction` of that vector.
The proof uses `Origin.lattice` to identify the two membership tests.
On this common domain the coefficient reductions agree by definition.

`Origin.familyTest_unit` uses the origin's indicator equality.
On a coset representative, the original real indicator embedded in
\(\mathbb C\) and the complex indicator both take the value one on
the lattice and zero outside. This identifies the test factor of the
family without any assumption on weights or integrals.

## Construction

`nonempty_fieldFrame_iff` supplies the residue identification and
uniformizer. `tameFrameExistence` and `tameGrading` supply a tame
frame and its grading. The family's Galois quotient is surjective
with open kernel containing inertia. Thus `tameQuotient` gives a
compatible quotient of the residue Galois group.

Apply `TestPinning.pairedOrigins` to the original test pinning twice
with the identity on simple roots. Integrality of the family supplies
the integral pinning. The two copies have the same quotient action.
Keeping the first origin gives the prescribed model, the finite grade
and the common positive denominator prime to the residue characteristic.
`Origin.familyTest_unit` now applies to every parameter and class.
For comparisons of different fields the quotient test lemmas also
apply separately to each origin of a matched pair.
