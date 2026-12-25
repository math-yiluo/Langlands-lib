# Factoring the pairing on the centralizer and the orbit

`Langlands.Endoscopy.Tempered.frameDiscriminant_identity` proves
`FrameDiscriminantStatement`. This linear algebra step for the regular
term calculation of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189, uses the same quotient determinant as
`Weighted.detModuloKernel` in `Weighted.JordanDeterminant`.

Use the basis $M=(c,p)$ to define an endomorphism $D$ by
$D(c_i)=c_i$ and $D(p_j)=d(p_j)$. It restricts to the identity on
$\ker d$, and induces the same map as $d$ on the quotient, as can be
checked on the basis. The product formula `LinearMap.det_eq_det_mul_det`
therefore gives $\det D=\det\bar d$.

Nondegeneracy gives $P_\beta(M,M)\ne0$. To prove that the matrix
$\Omega=(\beta(p_i,dp_j))$ is nonsingular, suppose $\Omega v=0$ and
put $y=\sum_j v_j p_j$. Then $\beta(p_i,dy)=0$ and
$\beta(c_i,dy)=-\beta(dc_i,y)=0$. Testing on the basis gives $dy=0$.
Now $Dy=y$ by the kernel property and $Dy=dy$ by the formula for $y$.
Thus $y=0$, and linear independence gives $v=0$.

The form $(z,w)\mapsto\beta(z,Dw)$ has matrix in $M$ equal to the
product of the Gram matrix of $M$ with the matrix of $D$. It also has
block form
$$
 \begin{pmatrix}
 (\beta(c_i,c_j)) & 0 \\
 (\beta(p_i,c_j)) & \Omega
 \end{pmatrix}
$$
because $dc_i=0$. Taking determinants of both presentations proves the
identity without dividing by the quotient determinant.
