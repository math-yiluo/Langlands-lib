# Extending the block diagonals to the absolute torus

The theorem `unitaryBlockTorus` proves `UnitaryBlockTorusStatement`: for both transfer products of the unitary Levi, arbitrary values on the middle positions extend to a character $t$ of the absolute lattice with the required triangular diagonals and signed block coordinates.

## Auxiliary results

`UnitaryBlocks.diagonal_values` triangularizes a single invertible complex matrix by `GLBlocks.triangular_form`. The determinant is the product of the triangular diagonal entries and is nonzero, so each entry defines a complex unit. For the second construction a private lemma uses algebraic closure to give a square root of each unit, again nonzero.

`UnitaryBlocks.assign` builds the character. It uses the equivalence `SplitBC.LeviBlocks.cellEquiv` between the disjoint union of initial intervals, middle interval and reversed intervals and the full set of indices. Given families of units $a$ and $d$ on the initial intervals, assign $a_j$ to the initial position $j$ and $d_j^{-1}$ to its reversal. On the middle interval retain the prescribed values. Extending from the coordinate vectors by `GLBlocks.fromAxes` gives the required lattice homomorphism.

## The two constructions

For the first construction take $a,d$ to be the diagonals of the triangular forms of $A_k,B_k$. The coordinates of $A_k$ are indexed by the initial axes, and those of $B_k$ by negatives of reversed axes. Conjugation transports each triangular calculation to the original matrix. The product constructor for `Coordinates` adds the two sums of weights, giving the signed block by `UnitaryBlocks.block_sum`.

For the second construction take both families equal to the chosen square roots, so $t(e_{j^*}) = -t(e_j)$ in the additive notation. Evaluation on each difference of an initial and reversed coordinate now gives the square of the chosen root. The triangular form of $A_k$ thus has precisely these differences as weights. Their sum is again the signed block.
