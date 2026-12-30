# From compact truncations to the Fourier density bound

`OrbitDensityBoundReduction.orbitDensityBoundReduction` proves the implication in [OrbitDensityBoundReduction](OrbitDensityBoundReduction.md). The proof uses Howe finiteness, the ordinary orbital integral estimates and all four estimates stated there as hypotheses. We retain the notation $d(x),\ell(z),J_x$ and $\sigma$ of that page. All Lie algebra integrals use the self-dual measure of the kernel. All group and quotient integrals use the given coherent measures.

## A fixed neighborhood of the first argument

Fix a regular semisimple point $x$ and a compact set $L$ of second arguments. Enclose $L$ in a compact open additive subgroup $r$. The Fourier transform of every test supported in $r$ belongs to the subspace of tests invariant under translation by the annihilator of $r$, which is open.

Take a compact neighborhood $K$ of $x$. By Howe finiteness the restrictions of $J_y$, $y\in K$, to this invariant subspace span a finite-dimensional space. Using [the generator expansion](DensityReductionProof.md), `common_patch` finds finitely many $q_i\in K$ and tests $s_i$ in the subspace with
$$
J_y(u)=\sum_i J_y(s_i)J_{q_i}(u)
$$
for $y\in K$ and all $u$ in the subspace. Local constancy at $x$ for the finitely many coefficients gives $J_y(\widehat f)=J_x(\widehat f)$ throughout one neighborhood for every $f$ supported in $r$.

Choose a closed matrix representation of positive dimension. Intersect this neighborhood with those given by the orbit height and torus cutoff estimates for the representation. Further restrict it so that $y$ is regular and $d(y)=d(x)$, using [local constancy on the regular locus](RegularLocusProof.md). In this intersection, `unitTest` takes $b$ to be the normalized indicator of a compact open neighborhood of $x$. Put $Y=\operatorname{tsupp} b$.

## Unfolding the cutoff

For regular $z\in L$ apply localization with $Y,L$ and a neighborhood of $z$ inside the regular locus and $r$ on which $\theta$ equals $\theta(z)$. The resulting test $f$ has integral one. The identity defining the density on regular tests, the preceding simultaneous constancy and localization give
$$
\theta(z)=J_x(\widehat f)=J_y(\widehat f)=J_y(\widehat h)
\qquad (y\in\operatorname{supp} b).
$$
Here $h$ is the replacement test of localization. Write $p_i(R)=c_i R^{n_i}$ for the four bounds in the order localization, orbit height, cutoff and growth. Set $R_0=\ell(z)$ and $R_i=p_i(R_{i-1})$. Each $R_i$ is at least one. Whenever $\widehat h(g^{-1}y)$ is nonzero, localization bounds the logarithmic scalar radius by $R_1$. The orbit height estimate then gives a representative of $T_y g$ of height at most $R_2$.

Apply the cutoff at $R_2$, obtaining a weight $w$ bounded in norm and support height by $R_3$. In `unfold_weight` the Weil formula on $w(g)u(g^{-1}y)$ puts the torus average of $w$ on the quotient, since $u(g^{-1}y)$ is constant on each left coset. The torus average is independent of the representative by right invariance of its Haar measure. It is one on every coset just identified. Thus `cutoff_eq` gives
$$
\theta(z)=d(x)\int w(g)\widehat h(g^{-1}y)\,dg
\qquad (y\in\operatorname{supp} b).
$$

## Interchanging the tests

Integrate the last identity against $b(y)$. The lemma `transpose` applies Fubini to continuous kernels multiplied by compactly supported factors in the two variables. The product of their compact supports gives integrability. In `transpose_weight` this first moves the group integral outside. For fixed $g$ the pairing gives
$$
\psi(B(v,g^{-1}y))=\psi(B(y,gv))
$$
by symmetry and invariance. Apply `transpose` again to the tests $b,h$ and this character. The quotient compatibility at $x$ gives right invariance of the group Haar measure, hence inversion invariance. Invert $g$ and move the group integral back inside to obtain
$$
\theta(z)=d(x)\int h(v)I(v)\,dv,\qquad
I(v)=\int w(g^{-1})\widehat b(g^{-1}v)\,dg .
$$

## Bounding the output

Inversion preserves $\sigma$. The growth estimate at $R_3$ therefore bounds every torus average of $g\mapsto w(g^{-1})$ in norm by $R_4$. Put $a=|\widehat b|$, a fixed test viewed as complex valued. For regular $v$, `cutoff_le` unfolds the integral on the quotient and uses ordinary orbital convergence to majorize its norm, giving
$$
d(v)|I(v)|\le R_4 |J_v(a)|\le R_4 C ,
$$
where $C>0$ is independent of $v$ by ordinary orbital boundedness. On the support of $h$, $v$ is regular and $d(v)=d(z)$. The lemma `integrated_cutoff_le` moves $d(z)$ into the integral, applies the pointwise estimate with majorant $|h(v)|R_4 C$, and uses $\int |h|\le 1$. It follows that $d(z)|\theta(z)|\le d(x)R_4 C$. Finally `polynomial_comp` writes $R_4=c\ell(z)^n$ with $c\ge 1$. The coefficient $1+d(x)cC$ is positive and works for every regular $z\in L$.
