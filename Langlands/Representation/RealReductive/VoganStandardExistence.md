# Existence of Vogan standard induction

For two modules $W,D$ of the same Harish-Chandra pair, with $D$ finite dimensional, `detTwist` tensors $W$ with the determinant line of $D$, using $W$ itself as the carrier. The compact action is multiplied by the determinant of the action on $D$. The Lie algebra action acquires a scalar summand given by `detDifferential`, the trace of the action on $D$.

The determinant is continuous by the continuity of the matrix coefficients in a finite basis. On tangent curves based at the identity its derivative is the trace by the matrix determinant derivative formula. The product rule gives the tangent condition for the twist. Cyclicity gives invariance of the trace under the compact action and its vanishing on brackets. Twisting keeps every orbit inside its old finite-dimensional span.

For a theta-stable parabolic $Q$, `standardInput` takes the inflated Levi module for $W$ and the full nilradical for $D$. The identity on the carrier witnesses the determinant twist required by `IsStandardInduction`. The geometric coinduction and Zuckerman maps allow the existence theorem for cohomological induction from this twist to be applied in degree `Q.degree`. This proves `exists_standardInduction` in the common enlarged universe, without asserting that the result is nonzero.
