# Proof of the discriminant weight formula

`Langlands.Endoscopy.Tempered.incidentWeight` proves
`IncidentWeightStatement`. The calculation explains the square root of
the absolute discriminant in the measure normalization used for the
regular nilpotent comparison in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189.

Extend the independent family $C_x b_i$ to a basis $M=(C_xb,p)$ of $Y$.
Write $P$ for the Gram determinant of $\beta$ in this basis and $Q$
for $\det(\beta(p_i,d_xp_j))$. The frame spans the kernel near $x$,
so `incidentDiscriminant` gives $P,Q\ne0$ and
$$
 \det\big(\gamma(b_i,b_j)\big)=D P/Q,
 \quad \gamma(u,v)=\beta(C_Xu,C_Xv),\quad D=\det(\bar d_X).
$$
As $D\ne0$, this proves nondegeneracy of $\gamma$.

Construct the retraction $R$ sending $C_x b_i$ to $b_i$ and $p_j$ to zero.
In the basis $M$ the form $\gamma(Rz,Ry)+\beta(z,d_xy)$ is block diagonal.
Indeed $d_xC_x=0$ and $d_x$ is skew-adjoint. The block determinants are
$D P/Q$ and $Q$, giving $D P$ in total.

Apply `quotientLatticeVolume` with this retraction and the two self-dual
measures. Both Fourier inversion constants are one. This gives
$\mu_\gamma(C_x^{-1}L)^2=|D|_F\mu_\beta(L)^2$. Taking the nonnegative
square root yields the identity.
