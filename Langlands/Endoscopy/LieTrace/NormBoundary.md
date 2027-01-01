# A nonarchimedean matrix test for a displaced chamber hull

`NormBoundaryStatement` is an internal sufficient criterion for the short
conjugator calculation in the Lie algebra trace formula. Its motivation is
the comparison of truncation weights in Waldspurger (1995), V.2–V.5,
pp. 62–64, and Arthur, *A local trace formula* (1991), §§4–5. The matrix
criterion is a separate way to test the boundary.

Let $Y$ be a positive orthogonal set whose projected vertices belong to
their respective closed chambers. Take $z$ in the closed chamber of $P$.
Write $x_i$ for the simple root coordinates of the projected vertex at $P$
minus $z$. Consider an independent obtuse family $b_j$ in another space,
a point $Z$ there, and coefficients $c_j$ among which every $x_i$ occurs.
The depth condition on $W=Z+\sum_j c_j b_j$ is

$$
 \langle b_j,W\rangle\ge
 \delta\langle b_j,b_j\rangle+3D/g_j.
$$

Here $D,\delta\ge0$, the conversion factors $u_j,g_j$ are positive, and
$u_j\delta\ge 3D$. Put $L_j=t_j-u_jc_j$ and
$h_j=g_j\langle b_j,Z\rangle$.

For each index take three invertible matrices $A_j,T_j,B_j$ over an
ultrametrically normed field. Use the largest absolute value of any entry
as the matrix norm. The two outer matrices have norm at most $\exp D$ and
the middle matrix has norm at most $\exp(L_j+D)$. Where $h_j>3D$ require
$c_j$ to equal some $x_i$ and impose `HasLeadingMatrix` with parameters
$L_j$ and $L_j+D-h_j$. Suppressing $j$, this means

* $T=rP_0+\sum_i N_i$ with $\|N_i\|\le\exp(L+D-h)$ for every block.
* $AP_0=a kP_0$ and $P_0B=b P_0 l$ with both $k,l$ and their inverses of
  norm at most one.
* $|rab|\,\|P_0\|=\exp L$.

For example, the two scalar relations are adapted to a highest line and an
opposite covector after removing compact factors. The statement assumes the
relations and estimates. It does not assert existence of such representations.

Then $z$ belongs to the closed convex hull of the projected vertices if and
only if every product $A_jT_jB_j$ has norm at most $\exp t_j$. At small
gaps, including equality $h_j=3D$, the depth condition supplies the slack
needed by `ChamberBoundaryStatement`.
