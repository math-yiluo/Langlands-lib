# The singleton branch of Proposition 4.8 with restricted cyclic stable descent

`Langlands.Global.Harris.proposition48RestrictedCyclicSingletonBranch.{uF, uV}` proves
`Proposition48RestrictedCyclicSingletonBranchStatement.{uF, uV}`.
`proposition48RestrictedCyclicSupercuspidalDescentSingletonBranch.{uF, uV}` proves
the companion `Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement`
by applying the first theorem with the restriction of B5 to B5r.
[Branch statements](HarrisProposition48RestrictedCyclicSingletonBranchStatement.md)

## The cyclic descent

The proof follows the child transport of
`proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTC`.
It applies `proposition48SingletonChildNormalization` at the trivial double coset and
transports the untwisted solution to a realization `T₀` over the prime cyclic step field
`D`. This gives the Mackey
induction relation and the complex-place parameters. Conjugate self-duality of `T₀`
gives a unitary central character. The supercuspidal component transported from the
child is at `w₀` above `Q.Ps.v`. Conjugate self-duality gives supercuspidality at `wc`
above the conjugate place. Both fibres of places are singletons and the two places of
the base are distinct.
[Child transport and auxiliary places](HarrisProposition48ExactStabilizerMultiplicitySingletonReductionTCProof.md)

The singleton Mackey condition and totally complex spectral rigidity and isobaric
invariance give Galois stability by `proposition48SingletonMackeyGaloisStableTC`.
The realization `T₀`, the two supercuspidality facts, unitarity, the auxiliary place
data and stability supply all the hypotheses of `RestrictedCyclicStableDescentStatement`
at `D/Q.E`. The output is one cuspidal class `c₀` whose weak base change is `T₀.isoClass`.
[Restricted stable descent](../../Automorphic/Unramified/RestrictedCyclicStableDescentStatement.md)

For each cuspidal descent of `T₀`, weak base change gives a unitary central character.
The proof constructs one spectral presentation of `T₀` with the two supercuspidal
components. B5r gives supercuspidality of the descent at both base places by using the
auxiliary places in both orders. The first clause of restricted B7 then compares the
complex-place parameters with those of `T₀` at a place above each complex place. The
singleton parameter identity gives the parameters induced from `Q.ξ`.
`proposition48InducedParameterRegularHighestWeight` gives regular highest weight.
[Regular highest weight](HarrisProposition48RegularHighestWeightProof.md)

## Selecting the weak induction

The private lemma `exists_monomialDescent_of_hasDescent` starts with `c₀` and the
regular-highest-weight and supercuspidality properties of every descent. It uses
`henniartTwistingCharacter` and `proposition48DescentTheorem12Twist` to obtain a
finite-order determinant twist of a representative of `c₀` for Theorem 1.2 with
multiplicity. The prime step excludes rank one since the normal closure would then
be the base. The spaced datum provides the even real degree for Theorem 1.2.

The restriction-of-characters theorem expresses the \(a\)-th powers of the twisted
descent's Euler polynomials as products for \(a\) monomial systems indexed by
norm-kernel twist exponents. The pair-pole reduction makes the exponents equal using
the self-pair, cyclic twist-sum and monomial twisted-pair logarithmic limits. The
polynomials have constant term one, so equality of their \(a\)-th powers identifies
the twisted descent's Euler polynomials with those of one monomial system.
`proposition48DescentUntwist` gives a weak induction of `Q.ξ` in the same descent
fibre. These steps start from the supplied weak base change relation for `c₀`.
[Descent selection](HarrisProposition48DescentMultiplicityReduction.md)
[Pair-pole reduction](HarrisProposition48DescentPairPoleReduction.md)

The selected class has a supercuspidal component and the induced parameters by the
comparison for every descent. Its regular highest weight implies regular algebraicity.
Its weak induction relation and the conjugate-inverse condition on `Q.ξ` give conjugate
self-duality by `weakInductionConjugateInverseSelfDualTC`. The proof uses the Library
theorems for the totally complex instances of rigidity and isobaric invariance.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998), Proposition 4.8 and proof, printed pp. 201–203, the
  exact-stabilizer condition (4.12), printed p. 204, and the correcting twist in
  the proof of Lemma 1.6, printed pp. 188–189. Registered `harris-1998-local-langlands`.
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*,
  J. Théor. Nombres Bordeaux 13 (2001), §5.5 and §§5.9–5.12, for the use of
  Theorem 1.2 with multiplicity and selection of the descent. Registered
  `henniart-2001-langlands-locale-gln-jtnb`.
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
  the Trace Formula* (1989), III.4.2(d), printed p. 202, and III.6.3, printed p. 217,
  for stable descent, and Lemma III.4.3, printed p. 204, for the cyclic pair identity.
  Registered `arthur-clozel-1989-base-change`.
