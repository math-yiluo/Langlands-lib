# Testing the first nonzero derived right adjoint

This is an internal homological step toward comparing individual standard
summands as in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421. It allows one to test the first
nonvanishing degree by mapping a submodule into the derived module.

For a complex $J$ of modules of a Harish-Chandra pair, `HasNonzeroClass`
means that the complex of pair maps from a given test module $T$ has a
cocycle in the indicated degree which is not a boundary. Assume that all
terms are injective, $J$ is exact in degrees below $n$, and $X$ represents
its degree $n$ cohomology. Any nonzero map $T\to X$ implies
`J.HasNonzeroClass T n`. The test may be nonprojective.

In degree zero the projection from cycles to cohomology is an equivariant
bijection. Compose the map with its inverse and the inclusion of cycles.
In higher degree, exactness and injectivity split off the initial term.
The tail starting at the kernel of the retraction still has injective terms,
and has the required exactness and cohomology one degree earlier. Induct
on the degree. A nonzero degree-zero class of the tail gives a cocycle
in the kernel of the retraction, hence can only be a boundary of the
original complex if it vanishes. In higher degrees a primitive would give
a primitive in the tail, using the projection onto the kernel in the first
term where the differential has changed.

For a termwise right adjoint to restriction along a geometric pair map,
`IsRightAdjointComplex.first_class` applies this argument on the target
pair. The right adjoint preserves injectives. Adjunction on maps commutes
with the differentials and reflects boundaries by bijectivity, so the
original complex on the source pair admits a nonzero class measured from
the restricted test. In particular this applies when the original complex
is an injective resolution of a parabolic coefficient.
