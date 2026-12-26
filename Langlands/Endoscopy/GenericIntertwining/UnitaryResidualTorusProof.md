# Reversal and the conjugate pairing on the middle interval

The theorem `unitaryResidualTorus` proves `UnitaryResidualTorusStatement`. It splits on whether the given base Weil element $x$ lies in the subgroup.

For a subgroup element $x$, triangularize $A=\phi_0(x,1)$. Apply `unitaryResidualParity` with the inverse of the chosen outside lift $s$. With $Y=\phi_0(sxs^{-1},1)$, the pairing gives $Y^t B A=B$. Thus $Y$ is conjugate by $B^{-t}$ to the dual matrix of $A$. Apply `classicalBlockDiagonals` to the dual and reverse the index bijection. This realizes both prescribed diagonals.

If $x$ is outside, use the same pairing with lift $x$ at its own square. Conjugation fixes the square, so its matrix has the characteristic polynomial of its inverse. The pairing also gives determinant one. For `classicalResidualDiagonal` use the labels $e_j-e_{j^*}$. They are distinct by evaluation against the position numbers, and stable under negation by reversal. This gives reciprocal spectral values, with value one at a fixed position. Choose a square root on the first position of each two-element orbit, its inverse on the second, and one on the fixed position if present. The resulting quotient under reversal recovers the spectrum. The argument works also for an empty interval. The Lean proof also treats separately the case where the square is outside the subgroup: there the zero family satisfies the conditions, the diagonal condition being vacuous.

The private lemmas `paired`, `halves` and `outside` in the namespace `UnitaryBlocks` carry these three steps: the reversed dual diagonal, the choice of square roots, and the reciprocal diagonal at an outside square.
