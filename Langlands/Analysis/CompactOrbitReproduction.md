# Reproduction from a finite-dimensional compact orbit

Let \(K\) be a compact subgroup of a locally compact second-countable
Hausdorff topological group. Both groups carry their Borel σ-algebras.
Let \(\nu\) be a finite measure on \(K\) that is positive on every nonempty
open set. In particular, normalized Haar measure has these properties.
For a continuous map \(F\) from \(K\) to a complex Hilbert space, suppose
the span \(W\) of its values is finite dimensional.
`CompactOrbitReproductionStatement` asserts that for each \(k\in K\)
there is a continuous scalar weight \(a\) with
\[
F(k)=\int_K a(l)F(l)\,d\nu(l).
\]
This gives the compact averaging formula for a \(K\)-finite vector by
taking \(F\) to be its orbit map and \(k\) the identity.

The proof takes the integral in \(W\) and considers the range of the linear
map \(a\mapsto\int_K a(l)F(l)\,d\nu(l)\). For a vector \(w\) perpendicular
to this range, the weight \(a(l)=\overline{\langle w,F(l)\rangle}\) gives
\(\int_K|\langle w,F(l)\rangle|^2\,d\nu(l)=0\), using the convention that
the inner product is linear in its second entry. Continuity and positivity
on open sets give \(\langle w,F(k)\rangle=0\) for each \(k\). The range
is a finite-dimensional subspace of \(W\), hence equals its double
orthogonal complement. Thus every \(F(k)\) lies in the range. The inclusion
of \(W\) into the Hilbert space commutes with the integral.

The compact averaging formula is used in Cowling, Haagerup and Howe,
*Almost L² matrix coefficients* (1988), Theorem 2, printed p. 104.
