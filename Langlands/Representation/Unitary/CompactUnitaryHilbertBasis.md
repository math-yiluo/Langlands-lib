# Hilbert bases from compact irreducible summands

`hilbertBasisOfOrthogonalSubspaces` takes a pairwise orthogonal family of
subspaces of a complex Hilbert space with dense sum and a finite orthonormal
basis of each subspace. The included basis vectors, indexed by the dependent
sum of the individual basis indices, form a Hilbert basis. Orthogonality in
different subspaces and orthonormality in each subspace give an orthonormal
family. Each subspace lies in its span by the finite basis expansion, so the
span is dense.

For a strongly continuous unitary action of a compact topological group with
its Borel measurable structure, `exists_orthogonal_irreducible_family_of_compact`
supplies such a family of finite-dimensional irreducible invariant subspaces.
On a nonzero closed invariant subspace, the compact rank-one averaging
argument in `CompactGroupFiniteType` supplies a nonzero finite-dimensional
invariant subspace. One of minimal positive dimension is irreducible. In
particular, every closed irreducible invariant subspace has finite dimension.
The orthogonal complement of the discrete part must be zero, since an
irreducible subspace there would also lie in the discrete part. The
orthogonal-family theorem in `DiscretePartHilbertSum` uses Zorn's lemma to
give the dense orthogonal decomposition. The restriction to each summand is
also algebraically irreducible because every subspace of a finite-dimensional
normed space is closed.

The decomposition is the compact unitary representation assertion in A. W.
Knapp, *Representation Theory of Semisimple Groups* (1986), Theorem 1.12(d),
printed p. 17. The indexed Hilbert basis follows by choosing orthonormal bases
of the finite-dimensional summands and applying the dense-span argument above.
Source ID `knapp-1986-representation-theory-semisimple-groups`, PDF SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
