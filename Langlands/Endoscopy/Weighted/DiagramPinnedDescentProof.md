# Descent of the aligned comparison of pinned centralizers

`diagramPinnedDescent` proves
[`DiagramPinnedDescentStatement`](DiagramPinnedDescent.md). In
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
p. 153, the correction of the geometric comparison of centralizers
must descend the map while preserving the specified Levi.

First apply `diagramPinnedAlignment` over the algebraic closure. Write
the pinned comparison as \(e=\psi\circ\operatorname{Int}(x)\).
Conjugation commutes with scalar extension and is natural under the
canonical descent isomorphisms. If the Galois conjugate of \(\psi\)
differs by \(\operatorname{Int}(z)\) on the source and the conjugate
of \(\operatorname{Int}(x)\) is \(\operatorname{Int}(w)\), the conjugate
of \(e\) is \(e\circ\operatorname{Int}(x^{-1}zw)\).

The torus square for the comparison and its Galois pullback shows that
this inner discrepancy normalizes the source torus. To test its
differential on a simple root vector, first apply the inverse Galois
action on the source, then the pinned map, then the Galois action on
the target. Each step gives a simple root vector. The equivalence of
simple roots and injectivity of the differential of \(e\) therefore
show that the discrepancy carries every simple root vector to a simple
root vector. `PinnedTwist.inner_trivial` makes the discrepancy trivial.

Now the group isomorphism is Galois invariant. The pulled-back torus
square and monicity of the target torus inclusion imply the same for
the torus isomorphism. Since \(F\) has characteristic zero, its
algebraic closure \(K\) is a Galois extension. Apply `Descent.GaloisHom.iso` to both, and use
faithful scalar extension to recover the inclusion square over \(F\).
The character and inverse cocharacter maps of the geometric torus
isomorphism are transposes by invariance of the lattice pairing. The
root and coroot equations and the original bijection of simple roots
complete the isomorphism of Galois pinning data. Exact recovery of the
torus map after scalar extension gives the dominant cocharacter
conclusion of the alignment theorem with the same correction \(x\).
