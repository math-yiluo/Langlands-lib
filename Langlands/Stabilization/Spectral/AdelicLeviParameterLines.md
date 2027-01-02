# Infinitesimal characters of twisted restrictions to a Levi subgroup

`AdelicLeviParameterLinesStatement` concerns the infinite adelic points over a number field $F$. Let $G$ be connected reductive, $Q$ a parabolic subgroup, $V$ its geometric unipotent radical, $M$ a rational Levi subgroup and $T$ a maximal torus of $M$. Assume $G,Q,M$ affine, $Q$ locally of finite type, and fix smooth structures of relative dimensions $d,e$ on $G,M$ and a proof of the adelic differential commutator identity for $G$.

Write $L,N$ for the complexified Lie algebras of $G_\infty,M_\infty$, respectively. Then $L$ is finite dimensional with central radical. The complex span of curve tangents at the identity of the image of $T_\infty$ in $G_\infty$ is a split Cartan $H$ in $L$. There is a linear lift $s:H\to N$ through the differential of $M_\infty\to G_\infty$. A nonzero linear form on $N$ vanishing on brackets remains nonzero on composition with $s$.

There is an integer $b\ge 0$ with the following property. For any index type $I$ and finite-dimensional subspace $W$ of $I$-tuples of complex plot-smooth functions on $M_\infty$, one can fix a finite set $B\subset H^*$ of size at most $b\dim W$. Consider any multiplicative plot-smooth $\chi:M_\infty\to\mathbb C$, functions $f_i$ plot-smooth on $G_\infty$ and left invariant by the image of $V_\infty$, and elements $g_i\in G_\infty$. Suppose the action of each $z\in Z(U(L))$ on each $f_i$ is multiplication by a common scalar $c(z)$. If the tuple
\[
 u_i(m)=\chi(m)f_i(mg_i)
\]
represents a nonzero element of $W$, then $c$ agrees everywhere with an algebra character having Harish-Chandra parameter
\[
 a-(d_1\chi)_{\mathbb C}\circ s\qquad\text{for some } a\in B.
\]
The derivative here is the complex-linear extension of the real differential. The set $B$ is fixed before $\chi,f,g,c$ are specified. There is no invariance requirement on $W$.

This is an internal counting step for the discrete spectrum. `InfiniteAdelicSplitCartanStatement` identifies the grading and `LeviParameterLinesStatement` supplies the finite set for the componentwise Levi centre action. In `levi_clause_of_congruence` differentiating a product by $\chi$ adds the character derivative to the generators. Applying the inverse shift on the Levi centre gives the minus sign above. If the derivative varies affinely with a nonzero bracket-annihilating direction, the parameters therefore lie on a bounded number of affine lines of nonzero direction. The statement gives no dimension estimate for spaces of actual automorphic restrictions.
