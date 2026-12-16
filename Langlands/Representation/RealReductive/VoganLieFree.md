# Free Lie modules under restriction

For a finite-dimensional complex Lie algebra $L$ and a set $I$,
`VoganLieFree.action` is the Lie action by left multiplication on the direct
sum of copies of $U(L)$ indexed by $I$. The set of generators and the
coefficient spaces can lie in independent universes. A family of vectors in
a representation gives `extend` by acting on each vector with the enveloping
algebra and summing the finitely many contributions. This is an intertwiner
and is surjective if the family contains every vector.

`lift_restriction` proves that the module remains projective on restriction
along an injective Lie map $j:Q\to L$ with $Q$ finite dimensional. Given a
surjection of $Q$-modules and a map into its target, consider one copy of
$U(L)$ at a time. Equivariance on $Q$ implies equivariance on $U(Q)$ by
induction on the enveloping algebra. Extend a basis of $j(Q)$ by a basis of
a complement. Choose lifts on complementary PBW monomials and apply
`pbwLeftCoinduction`. Its uniqueness clause shows that the resulting map
lifts the given one. Summation in the free module proves the general case.

This is a generalization of the argument of
`EnvelopingCentralLift.covariant_lift` to arbitrary universes and embeddings,
followed by passage to direct sums. It allows a free resolution to be used
for the compact subalgebra in a lowest compact type argument of the kind
in Vogan, *Representations of Real Reductive Lie Groups* (1981), §5.4.
