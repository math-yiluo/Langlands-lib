# Compact root basis for the complexified compact Lie algebra

The complexification of a compact Cartan subalgebra lies in the fixed algebra of
the Cartan involution. `complexCartanInK` views it inside the complexified compact
Lie algebra, with the original Cartan identified by `complexCartanInKEquiv`.

The Cartan involution acts on each nonzero root space by \(1\) or \(-1\) because
the root space is one dimensional and the involution squares to the identity.
It acts by \(1\) on the zero root space, which is the complexified Cartan. The
nonzero root spaces fixed by the involution are precisely the compact root
spaces.

`exists_sortedWeightBasis_kAlgebra` restricts the ambient sorted Cartan weight
basis to these fixed vectors in the same order. For a chamber element defining
\(\Delta\), the positive labels in the restricted basis are exactly the roots
in `compactPositiveRoots Δ`. This yields the root basis for the compact Casimir
calculation used in Knapp, *Representation Theory of Semisimple Groups* (1986),
p. 464.
