# Simultaneous diagonalization and refinement in a dual Levi

The comparison `Parameter.RefinesDiagonal` in
`ArchimedeanComplexRefinement` uses a triangularization at each Weil
element. The following construction derives it from a single change
of basis. It applies to any group \(W\) equipped with a topology and a
continuous character \(\eta:W\to\mathbb C^\times\). Both parameters have
split action and the same \(\eta\).

## Reading a fine parameter

Suppose the fine Levi \(L\) has full split centre. A nonzero entry of
\(\phi(w)\) forces its row and column weights to have equal restriction
to this centre. Both restriction and the weight indexing are injective,
so \(\phi(w)\) is diagonal (`diagonal_of_full`). If the split twist also
fits \(L\), `block_det_of_full` identifies the determinant of the
\(i\)-th coordinate block with the diagonal entry at `low i`. Indeed,
apply `det_blockClass` with identity conjugator. The weight sum of this
block is the single coordinate axis by `sum_weight_block` and `block_full`,
and evaluating the torus on this axis reads that entry.

## Changing basis

`ψ.LeviConjugate φ` requires one matrix \(g\) in the dual group preserving
the weight blocks for the coarse Levi \(C\), with
\(g^{-1}\psi(w)g=\phi(w)\) for every \(w\). For \(L\) as above, these
conjugates are upper triangular and their torus coordinates agree with the
fine block determinants. This proves `refinesDiagonal_of_conjugate`.
For any \(L\), `bounded_of_conjugate` transfers boundedness of \(\psi\)
by enclosing the closure of the fine image in the compact conjugate of
the closure of the coarse image.

`ψ.LeviDiagonalization` supplies such a \(g\) with diagonal conjugates,
without specifying \(\phi\). Its `fine L` constructs the parameter for any
Levi \(L\) of the same kind and rank. Conjugation preserves continuity,
dual group membership and the split cocycle law. Diagonality gives every
required block condition. The resulting parameter satisfies `conjugate`,
hence `bounded` for bounded \(\psi\) and `refinesDiagonal` under the two
fine Levi hypotheses above. `standard` takes the identity change of basis
when \(\psi\) is already diagonal. Existence of a simultaneous change of
basis in general is a separate hypothesis.
