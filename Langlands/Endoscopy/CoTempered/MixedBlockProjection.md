# Projections onto the Artin blocks of a tempered parameter

For the ordinary labels of the mixed GL rows of AGIKMS, Corollary 4.5.3 and
§7.6, one needs a single block for the irreducible base and control of the center
for every block of a tempered parameter. These two facts use different features
of simultaneous block coordinates.

`BlockDecomposition.project` changes basis and extracts one block of a vector.
The block matrix formula shows that the projection intertwines the actions. If
two distinct blocks occur, a coordinate vector in the second block gives a
nonzero vector in the kernel of the first projection after undoing the basis
change. A vector nonzero on the first block shows the kernel is proper. This
proves `single`. On a tempered A-parameter the Arthur factor acts trivially, so
its invariant subspaces are detected by the associated Artin representation.
The positive dimension ensures there is at least one index. The trace sum
therefore gives the full character identity in `Shape.baseBlock`.

`det_norm` applies the continuous function taking the norm of the determinant
of a diagonal submatrix after the fixed conjugation. Compactness of the closure
of the Weil image gives a uniform upper bound. The value on any group element
is the norm of the block determinant character. Evaluating on all positive
powers and then on the inverse forces this norm to equal one.
