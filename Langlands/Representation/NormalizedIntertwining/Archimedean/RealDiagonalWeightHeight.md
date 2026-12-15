# Heights for a bounded weight module

`realDiagonalWeightHeight` treats a coefficient with `RealDiagonalWeightBasis` for paired coordinates. Assume that the parabolic is block triangular for grades $e$ in these coordinates and that its Levi projection keeps exactly the entries of equal grade. Twist the parabolic action by a scalar Lie action through this projection and twist the Levi action by the same scalar action.

The theorem gives a finite basis with integer heights. The parabolic action has zero entries from a higher to a lower height. The action of the projected element is obtained by keeping precisely the equal-height entries of the parabolic action.

The argument extends the commutator computation of `RealSegmentTranslationFiltration`. Assign to a basis vector of integral weight $w$ the integer $\sum_i w_i e_i$. The grading diagonal has this eigenvalue. Commuting it past a matrix unit $E_{ij}$ and evaluating coordinates with `realDiagonalWeightCoordinate` forces every nonzero entry of the action of that unit to shift height by $e_i-e_j$. Summing over matrix units gives both assertions for the untwisted action. The scalar twist contributes only on the diagonal, where it is identical for the two actions.
