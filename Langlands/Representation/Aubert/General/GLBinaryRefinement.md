# Refining both blocks of a matrix Levi

Take positive sizes $a,b$ and the ordered shape $C=(a,b)$ of
`Shahidi.twoBlocks`. For sets $s,t$ of internal cuts,
`binaryRefinement` assigns the shapes determined by $s,t$ to blocks
zero and one respectively. The flattened shape describes the two
subdivisions in the original matrix coordinates.

`leftEdge` sends $i$ to $i$ and `rightEdge` sends $j$ to $a+j$, with
indices beginning at zero. These edges are uncut in $C$. To prove
`edge_cases` we check that the only edge outside their ranges, at
$a-1$, has endpoints in distinct blocks. The two flattening lemmas show
that these same edges are uncut in the flattened shape precisely when
$i\notin s$ and $j\notin t$, respectively. The argument tests equality of
the block numbers at the endpoints and uses
`blockIndex_flatten_index_eq_iff` to reduce to a single block.

Over a commutative ring, `binaryRefinement_mem` tests a block diagonal
matrix against the parabolic and unipotent radical of the flattened
shape. The composed parabolic comparison in refinement coordinates and
`flattenedUnipotentComparison` express each test as membership in a
preimage along the Levi projection. On block diagonal matrices that
projection recovers the two blocks. Evaluating the refined subgroup
condition at the two indices gives the individual tests for the shapes
of $s$ and $t$.
