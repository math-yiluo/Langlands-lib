# Passing the discriminant comparison to a limit

`Langlands.Endoscopy.Tempered.incidentDiscriminant` proves
`IncidentDiscriminantStatement` for the normalization of regular orbital
terms in [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.

Write $D_w$ for the determinant modulo the kernel of $d_w$, and $S_w$
for the Gram determinant of $c(w)$. On `frameDilationLocus`, conjugation
by $g$ identifies $d_w$ with $a d_X$. The conjugation does not change the
quotient determinant by `Weighted.LeviDiscriminant.detModuloKernel_conj`.
Scalar multiplication leaves the kernel unchanged and scales the quotient
determinant by $a^{\dim(Y/\ker d_X)}$. In the Gram matrix of $c(w)$ the
isometry $g$ disappears, while row and column $i$ both acquire $a^{k_i}$.
Consequently $D_w=rD_X$ and $S_w=rS_X$ for the same nonzero
$r=a^{\sum_i 2k_i}$.

Set $M_w=(c(w),p)$, $P_w=P_\beta(M_w,M_w)$ and
$Q_w=P_\beta(p,d_wp)$. These determinants are continuous by continuity of
their entries. Linear independence is open for finite families over the
complete field, so $M_w$ is a basis near $x$ by the dimension count. On
this neighborhood, after restricting to where $c(w)$ spans the kernel,
`frameDiscriminant_identity` gives
$$
 P_w\ne0,\quad Q_w\ne0,\qquad P_wD_w=S_wQ_w.
$$
At points of `frameDilationLocus` in this neighborhood cancel $r$ to get
$P_wD_X=S_XQ_w$. These points meet every neighborhood of $x$, so the two
continuous functions have the same value at $x$. Division by $Q_x\ne0$
proves the formula.
