# Polynomial coordinates of the tame Levi quotient

Let a Levi quotient chart identify the characters and the Levi roots with
those of $P$. Suppose the set of roots is finite, the character lattice is
finite free, and a regular ambient vector exists over an extension $K/k$.
If the ambient Weyl order is invertible in $K$, `generators_of_regular`
gives homogeneous polynomial generators of the invariant algebra over $k$,
in positive degrees and indexed by the full character rank.

The proof adapts the graded argument of `Ngo.toralPolynomiality_of`.
Evaluating any Levi root form on the regular vector shows it is nonzero.
The chart gives invertibility of the Levi Weyl order in $k$. These two facts
suffice for `ToralWeyl.flat`. Apply `gradedFiniteFlatFree` to the finite flat
toral algebra over its invariants. The resulting free module allows regularity
to descend from the polynomial algebra. In toral coordinates the invariant
subalgebra is closed under homogeneous components, so
`gradedRegularSubalgebraPolynomial` gives generators. Homogeneity persists
under changes of the character basis.

For any such system $T$, `InvariantCoordinates.point` evaluates an invariant
at a tuple $x$ by writing it as a polynomial via $T^{-1}$. Values on the
generators determine the point and recover $x$. The generator jet test is
therefore one valuation bound per coordinate.

For a group acting on the root datum, `rational_iff` expresses twisted
rationality by evaluating the polynomials of the transported generators.
In the cyclic case choose a lift $\sigma$ of a generator of the quotient.
By `rational_iff_generator` it suffices and is necessary that the kernel
fix each coordinate and that the transport equations hold for $\sigma$.
The equations extend from the generators to all invariants by equality of
algebra maps, then to powers of $\sigma$ by induction. Every other Galois
element agrees on the coordinates with such a power because their quotient
lies in the kernel.
