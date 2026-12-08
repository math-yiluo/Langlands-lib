# Power splittings of finite central coverings

`PositiveRealTorusLiftStatement` says that a morphism from a split torus
to an affine group scheme over a number field induces a map on the intrinsic
positive real subgroup that lifts uniquely and continuously through a
finite central covering of the adelic group. The lift is a group
homomorphism whose composite with the covering projection is the
given map.

`IsFiniteCentralCovering.existsUnique_lift_of_powers` gives a more general
sufficient condition. Let \(H\) be a nilpotent topological group and
\(j:H\to G(\mathbb A_F)\) a continuous homomorphism. Suppose every
positive power map on \(H\) is bijective and sends the identity
neighborhood filter to itself. For the covering projection \(\pi\), set
\(n=|\ker \pi|\). Pull the covering back along \(j\) as a subgroup of
\(H\times E\). The first projection of this subgroup is surjective with
central kernel killed by \(n\). The theorem `nilpotentPowerSection`
constructs its homomorphic section. Composing with the second projection
gives the lift. The power map condition at the identity and the local
homeomorphism property of \(\pi\) give continuity through
`GenuineAutomorphic.continuous_lift_of_isLocalHomeomorph`. Two lifts
agree on \(n\)th powers because their values on a common argument differ
by an element of the central kernel, and \(n\)th powers exhaust \(H\).

`positiveRealTorusLift` applies this result to the intrinsic positive
subgroup of a split torus. The topological group equivalence
`PositiveRealTorus.positiveLogEquiv` turns the \(n\)th power map into
scalar multiplication by \(n\) on the real character dual. Multiplication
by \(1/n\) is its continuous inverse for \(n>0\). The resulting
homeomorphism fixes the identity, which establishes the condition on
neighborhood filters.

The covering hypotheses are those of Mœglin and Waldspurger,
*Spectral Decomposition and Eisenstein Series*, Cambridge University
Press, 1995, §I.1.1. The positive real torus construction uses logarithmic
coordinates on character values, as in the split torus argument in
§I.1.4, p. 6. The power argument derives the lift from these hypotheses
and coordinates.
