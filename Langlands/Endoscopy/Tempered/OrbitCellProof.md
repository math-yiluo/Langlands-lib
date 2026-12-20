# The orbital integral of the dual cell

`orbitCell` proves `OrbitCellStatement`. The argument uses the local
geometry and measure normalizations in the spirit of Remark 2 and Lemma 3
of S. Varma, *On a result of Moeglin and Waldspurger in residual
characteristic 2*, PDF p. 6.

First evaluate a test equal to $\mathbf 1_{P_n}$ with
$P_n=x+t_nL^\perp$. Put $H=\operatorname{Stab}_G(x)$. For all
sufficiently large $n$, `OrbitPatch` supplies a compact open subgroup
$K_n$, and the point $g^{-1}x$ lies in $P_n$ precisely when it equals $k^{-1}x$ for
some $k\in K_n$. This condition means $gk^{-1}\in H$, so the pulled-back
indicator is the indicator of the image of $K_n$ in $H\backslash G$.
`measureReal_conjugateIntersection_mul_cosetImage` at the identity
shows that its integral times $dh(H\cap K_n)$ is $dg(K_n)$. Since
$a_n=|t_n|_F$ is nonzero, cancelling $a_n^m$ gives integral $a_n^d$.

For $S_n=t_n^{-2}x+(t_n L)^\perp$, the membership of $t_n^{-2}y$ in
$S_n$ can be checked by pairing $t_n^{-2}(y-x)$ with every $t_n u$ for
$u\in L$. Bilinearity moves $t_n$ to the second argument. The resulting
condition is $t_n^{-1}(y-x)\in L^\perp$, or $y\in P_n$.
Thus `scalarDilation` by $t_n^2$ takes a test equal to
$\mathbf 1_{S_n}$ to one equal to $\mathbf 1_{P_n}$. Homogeneity and
cancellation of $a_n^d$ give the desired value one.

For any compact additive subgroup, the tube lemma applied to scalar
multiplication near zero gives uniform contraction into each neighborhood
of zero. A nonzero scalar acts by a homeomorphism, preserving openness and
compactness. Apply this argument both to $L$ and to its compact annihilator.
For a distribution $D'$ whose closed support avoids $x$, the translated
sets $P_n$ therefore eventually miss that support. In the locally compact
totally disconnected space $Y$, `Distribution.mem_supportedOn_support`
implies that $D'$ vanishes on the resulting dilated tests. Homogeneity
gives zero on the original tests.
