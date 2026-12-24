# Torus values on the middle interval of a unitary Levi

Let $H$ be the Weil subgroup of the quadratic extension in the common closure. Write $\phi_0$ for the residual parameter of degree $m$, identified with the representative of a tempered unitary parameter as in `QuasiSplitUnitary.IsTemperedLeviParameter`. Fix an outside lift $s$. Write $j^*$ for reversal of the $m$ positions and suppress the identity in the Deligne factor.

`UnitaryResidualTorusStatement` gives nonzero complex values $t_j$ for each given base Weil element $x$ with the following triangular diagonals, indexed up to bijection.

* For $x\in H$, the matrices $\phi_0(x)$ and $\phi_0(sxs^{-1})$ have respective diagonals $t_j$ and $t_{j^*}^{-1}$.
* For $x\notin H$, one can arrange $t_{j^*}=t_j^{-1}$, and the diagonal at $x^2$ is $t_j/t_{j^*}$.

The displays in Lean take the membership proofs for the conjugate and square as explicit arguments. The notation `Additive` writes multiplication of units as addition. The triangularizations are separate, so no simultaneous eigenbasis is assumed.

This is a consequence of conjugate parity for the middle interval in the unitary calculation of AGIKMS, Appendix A.6, Lemma A.6.1. At an outside square the reciprocal spectrum has determinant one, permitting the value one at an unpaired position. Reversal here agrees with the pinned action after inserting the middle interval into the absolute coordinates.
