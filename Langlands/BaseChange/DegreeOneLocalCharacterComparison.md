# Degree-one character comparison on concordant tests

`Langlands.BaseChange.degreeOneLocalCharacterComparison` proves
`Langlands.BaseChange.DegreeOneLocalCharacterComparisonStatement`. It compares
the ordinary trace distributions on a regularly supported concordant pair
of Schwartz–Bruhat functions. The base field is a nonarchimedean local field of
characteristic zero. The upper algebra is a finite commutative algebra with
its module topology and a cyclic action of degree one. The lower
representation is the pullback of the irreducible admissible upper
representation along the topological group isomorphism given by base change.
The upper Haar measure is the pushforward of the lower one.

In degree one, the generator acts trivially and the cyclic norm is the
identity. Association implies that the preimage of the upper element is
conjugate to the lower element. In particular, the pullback of the upper test
is supported on the regular semisimple set.

The ordinary character regularity theorem supplies values of the lower
character on that set. Uniqueness of local values and the conjugation formula
give conjugacy invariance. The upper weight is the lower character value
composed with the inverse of the group isomorphism. These two weights agree
on associated orbits, so `AreConcordant.mul_of_orbitValues` preserves
concordance after multiplication by the weights.

`HasLocalValue.integrable_mul_and_eq_integral` identifies the two traces on
the lower group with integrals against the character values. The trace
transport formula and Haar pushforward identify the trace of the pulled-back
upper test with its upper weighted integral.
`concordantIntegrableIntegralEquality` equates the resulting integrals on the
two groups.

The comparison is the ordinary trace identity induced by the degree-one
case of the lift character relation in Arthur–Clozel (1989), Chapter 1,
Definition 6.1, printed p. 51. Concordance follows Henniart–Lemaire (2011),
I.2.5, printed pp. 17–18. The proof derives the trace identity from local
character regularity and the Weyl integral comparison.
