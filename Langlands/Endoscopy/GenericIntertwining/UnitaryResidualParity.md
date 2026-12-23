# Conjugate pairing on a residual unitary parameter

Let the kernel of a quadratic Weil character $q$ be the Weil subgroup of $D/F$ in the common closure. Suppose $\phi_0$ on that subgroup identifies with a representative of a tempered parameter of the unitary group of degree $m$, in the sense used in `QuasiSplitUnitary.IsTemperedLeviParameter`.

`UnitaryResidualParityStatement` asserts that for any $s$ outside the subgroup there is an invertible matrix $B$ such that, for $x$ in the subgroup and $d$ in the Deligne $\mathrm{SL}_2$,

$$\phi_0(s^{-1}xs,d)^t B\phi_0(x,d)=B,$$
$$B^t=(-1)^{m-1}B\phi_0(s^2,1),\qquad \det\phi_0(s^2,1)=1.$$

The exponent in Lean is natural subtraction, so the formula includes the empty matrix in degree zero. The membership of the conjugate and the square is expressed by explicit arguments to the formulas.

These are the matrix consequences of the conjugate parity condition in `Classification.Index.Fits`, transferred to the representative used in the Levi parameter and to the specified outside lift. The determinant follows because $m(m-1)$ is even. For the unitary calculation in AGIKMS, Appendix A.6, Lemma A.6.1, the pairing relates the two conjugate diagonals on the middle interval and controls the spectrum at the square of an outside lift.
