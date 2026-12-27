# Exhaustion of the dual centralizer by the plane signs

Suppose that the absolute values of the integral exponents $e_i$ are pairwise distinct. One exponent may be zero. Write $W_e$ for the real Weil action from the corrected cocycles of `ofWeights e` and $J$ for the matrix exchanging the axes on every plane.

`centralizing_matrix_signs` shows that every $A\in\mathrm{SO}(J)$ commuting with $W_e$ is a `signElement`. To see this, `axisWeight` assigns the two weights $e_i,-e_i$ to plane $i$. Commutation with the complex subgroup forces equality of the axis weights at every nonzero entry of $A$. This uses surjectivity of $z\mapsto z/\bar z$ onto the circle and separation of integral powers there. Distinct absolute values now force the entries between different planes to vanish.

On each plane, commutation with $W_e(j)=J$ gives a block
\[
   \begin{pmatrix}a&b\\ b&a\end{pmatrix}.
\]
The isometry equation and commutation with $J$ give $A^t A=1$, hence $a^2+b^2=1$. On a nonzero weight plane, separation of the opposite characters forces $b=0$ and the block determinant is one. The product of all block determinants is one by reindexing $A$ as a block diagonal matrix. Therefore the possible zero weight plane also has determinant one. Subtracting $a^2-b^2=1$ from the norm equation gives $b=0$ there too. Reading off the signs $a=\pm1$ proves the claim.

Given an elliptic lift and `OrientedSpectrum φ e`, `parameter_signs` constructs a group isomorphism from `PairSigns m` onto `φ.dualCentralizer`. It takes $u$ to $g^{-1}\operatorname{dualSigns}(u)g$ for the same $g$ that intertwines the section with $W_e$. Injectivity comes from the diagonal entries. For surjectivity, conjugate a centralizing dual element by $g$, apply the matrix calculation, and reorder the resulting signs by `chamberOrder`. The distinctness hypothesis follows in particular from `OrientedSpectrum.signed` given a matching discrete orthogonal sum.
