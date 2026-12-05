# Admissibility from finite-dimensional isotypic subspaces

`Langlands.Archimedean.FiniteIsotypicAdmissibilityStatement` concerns a
strongly continuous unitary representation \(\pi\) on a complex Hilbert space
and a subgroup \(K\) with the induced topology. Assume that for each
continuous irreducible unitary matrix representation \(\tau\) of \(K\), the
closed \(\tau\)-isotypic subspace
`Langlands.Analysis.isotypicSubspace` is finite-dimensional. Then
`Langlands.Archimedean.IsAdmissible` holds. Its intertwiner spaces are
finite-dimensional for all finite-dimensional continuous matrix
representations of \(K\).

## Proof

The proof of `Langlands.Archimedean.finiteIsotypicAdmissibility` uses the
sum \(M(V)\) of the images of all \(K\)-intertwiners from a finite-dimensional
algebraic representation \(V\) into the Hilbert space. If \(V\) is irreducible,
a nonzero intertwiner identifies \(V\) with its image. An orthonormal basis
of that image gives a unitary matrix model of \(V\). The matrix coefficients
of this model are continuous by strong continuity of \(\pi\), and every
intertwiner from \(V\) then has image in the corresponding finite-dimensional
closed isotypic subspace. If all intertwiners are zero, \(M(V)=0\).

For a proper nonzero invariant subspace \(U\subset V\), induction on
dimension gives finite-dimensional \(M(U)\) and \(M(V/U)\).
The orthogonal projection \(P\) onto \(M(U)\) commutes with the \(K\)-action
by `Langlands.Analysis.starProjection_map_of_invariant`. For every
intertwiner \(T\) from \(V\), the map \(T-PT\) vanishes on \(U\) and descends
to an intertwiner from \(V/U\). Consequently \(M(V)\) is contained in the
finite-dimensional sum \(M(U)+M(V/U)\). Restricting the codomain of each
intertwiner to \(M(V)\) embeds the space of intertwiners into the space of
linear maps from \(V\) to \(M(V)\).
