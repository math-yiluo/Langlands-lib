# Cartan pairing of root bases

The differential of Cartan is $X\mapsto-X^\dagger$. It exchanges opposite
restricted root spaces by `dagger_mem_rootSpace` and is involutive.
`RootBases.CartanPaired` asks that it take each basis vector of nonzero
weight into the common set of basis vectors. `RootBases.paired` keeps the
bases on positive roots and supplies the bases on negative roots by this
linear equivalence. It leaves weight zero unchanged. Reindexing preserves
the range, which gives `cartanPaired_paired` in both orientations.

For two parabolics refining a common one by opposite inner parabolics and
a relative lift $w$ represented by one, `Wall.Refines.inner_eq_reverse`
identifies the inner nilradical at the target with `w.reverseSpace`.
`RootBases.wallBasis` transports the inversion basis along this equality.
Transport back returns the original basis, vector by vector.

Suppose both labels have representative one and the bases are Cartan
paired. The weight of each selected vector is nonzero. Indeed, the zero
root space is disjoint from the sum over the inversions of the inverse
lift, and basis vectors are nonzero. Now `wallBasis_backward` shows
that transporting the Cartan image of the wall basis into the reverse
inversion space gives vectors in the opposite inversion basis. The proof
uses `mem_inversionBasis` to recognize them in the ambient algebra. This
is the inclusion of basis ranges required by `addHaar_eq_of_subset`.
