# The matrix chart over the Frobenius extension

`RelativeCM.upperProduct` gives the matrix and scalar ring maps over the common Frobenius extension in the product comparison of Clozel §6.1, pp. 282–285. It uses the unramified charts of Kottwitz §4, pp. 249–250.

`evaluateMatrix` reads a matrix in the upper model at the original CM places by applying the coefficient equivalence entrywise. `upperMatrix` regroups the existing extension chart by the places of the real subfield and applies the inverse of `evaluateMatrix` in each fibre. The resulting entry for a pure tensor $e_L(s)\otimes a$ is the field-coordinate image of $m\otimes s$, where $m$ is the corresponding tuple of base chart entries for $1\otimes a$. This follows by applying the injective coefficient equivalence and computing at every original place.

The standard adjoint takes the coefficient conjugate of the entry with reversed and exchanged indices. On pure tensors, compatibility of the base chart with the adjoint and the formula for coefficient conjugation therefore imply compatibility of the extension chart. The formula for the action on the scalar tensor factor gives Frobenius equivariance. Additivity gives both identities for all elements. Setting $a=1$ in the entry formula gives the scalar matrix for the common multiplier inclusion `diagonalExtension`.
