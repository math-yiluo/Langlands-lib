# Invariant distribution vanishing near a fiber

`exists_open_invariantSupportedIn_vanishing` considers a continuous map from a topological
ring to a Hausdorff space that is invariant under conjugation by units. If a Schwartz–Bruhat
test vanishes against every invariant distribution supported on the fiber over a point, it
vanishes against all such distributions supported over some open neighborhood of the point.
Support here is the annihilator condition in `invariantSupportedIn`, which uses the closure
of the conjugation saturation.

The proof takes the sum of two subspaces of tests. The first is spanned by differences
between a test and its conjugates. The second is the kernel of restriction to the closed
fiber. A distribution annihilating the sum is invariant and supported on the fiber, so it
annihilates the given test. The double-annihilator identity for the algebraic dual
decomposes the test into a conjugation-difference term and a term vanishing on the fiber.
The image of the latter term's compact support is closed and omits the fiber parameter.
Its open complement gives the neighborhood. The latter term vanishes on the closure of
the preimage because its zero set is closed, and the preimage is conjugation invariant.

`exists_open_leftRegularCoefficients_vanishing_of_nilpotentOrbitals` takes the characteristic
coefficients of left multiplication as the invariant map. The zero fiber is the nilpotent
cone. Assuming that its invariant distributions are spanned by the nilpotent orbitals, the
vanishing condition on a test can be checked against those orbitals. A finite family of tests
has a common open neighborhood by finite intersection. For an element whose coefficients
lie there, the result applies to each convergent orbital distribution with a compatible
quotient measure, by its membership in `invariantSupportedIn {x}` and monotonicity.

The vanishing argument is the algebraic dual form of the compact-support step in Robert E.
Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, Clay Mathematics
Proceedings 4 (2005), §6.4, Lemma 6.2, pp. 419–421. The Lie algebra use is the vanishing needed
in the germ expansion in §17.2, p. 460. The Lean proof uses the annihilator of conjugation
differences to express invariance and uses the left-regular characteristic coefficients
for the algebra of the unit group.
