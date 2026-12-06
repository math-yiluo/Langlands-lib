# Parameter shifts for the adjacent intertwining integral

For a refinement of a block shape with consecutive coordinates, a shift
constant on each coarse block gives the same Iwasawa twist in both shapes.
The proof uses `parabolicRefinementEquiv` to regard a fine parabolic matrix
as coarse parabolic with each coarse diagonal block in its inner parabolic.
`determinant_blockParabolic` expresses each coarse determinant as the product
of the fine ones. Reindexing the inner blocks preserves their determinants.
Applying the unramified character to each product and regrouping the factors
gives equality on the parabolics. A fine Iwasawa factorization then yields
the identity for every matrix.

`adjacentMergeParameter` reads the shift from the first fine block in each
coarse block. If the shifts of the exchanged pair agree, pulling the merged
shift back recovers the original one. The two ordered block shapes refine
the same merged shape. The signed Weyl representative preserves the merged
block labels and is compact, so the merged parabolic twist of its inverse
is one. The inversion radical belongs to the target unipotent radical, and
its finer twist is one because every target diagonal block is the identity.
The refinement identity transfers this value to the merged shape.

`iwasawaTwist_adjacent_integral` combines these identities with invariance
under right multiplication by a compact element. Applying
`inducedEval_extendParameter` then shows that if two parameters have the
same adjacent difference, transporting the input section preserves every
value in the integrand at a compact point.
