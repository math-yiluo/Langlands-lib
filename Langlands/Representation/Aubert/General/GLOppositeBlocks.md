# Rational points of opposite block parabolics

Take the upper chamber in the diagonal torus of $\mathrm{GL}_n$ and a
block shape $B$. For any standard cocharacter of the root subset of $B$,
`oppositeBlocks` restricts the continuous matrix chart to the opposite
parabolic on rational points. The target is the lower matrix parabolic of
$B$. The result holds over a field with a topological ring structure.
`opposite_mem` gives the underlying membership test and also identifies
the opposite unipotent radical with its matrix counterpart.

The proof uses `groupHom_neg_comp_eq_oppositeCocharacter` to replace
inversion of the cocharacter by negation of its weights. By
`standardCocharacter_weight_lt_iff` the original weights have the same
strict comparisons as the block weights. Negating the weights thus makes
the dynamic entry tests impose vanishing above the block diagonal for
the parabolic, and additionally identity diagonal blocks for the
radical. `negative_weights` verifies both tests in block coordinates.
The induced ring isomorphism on entries preserves these tests, which
passes the dynamic formulas to the rational point chart.
