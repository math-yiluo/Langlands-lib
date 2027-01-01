# Separating Hermitian tests on fixed spaces

`LevelTestsStatement` concerns standard families $J_s:H\to K$ and $O_s:K\to H$
in opposite directions for a common Levi over a nonarchimedean local field
of characteristic zero. The two finite dimensional spaces are full fixed
spaces for the same open subgroup contained in the chart compact subgroup.
Each standard family is taken on the same subset $S$ of its regular parameters.

For every pair $(x,y)\in H\times K$ other than $(0,0)$ there exist linear maps
$f:H\to V$ and $g:K\to W$ to complex inner product spaces, with
$(f x,g y)\ne (0,0)$. For some $k\in\mathbb C^\times$ and $C\in\mathbb R$
independent of $s\in S$, one has

$$
\langle f(O_s w),f v\rangle=k\langle g w,g(J_s v)\rangle,\qquad
\|f v\|\le C\|g(J_s v)\|
$$

for all $v\in H$ and $w\in K$. The individual maps may have kernels, and the
constants may depend on the choice of maps.

This internal statement is motivated by compact Hermitian adjunction and the
irreducible inverse estimate of `IntertwiningBound`. It is designed for estimates
on common eigenspaces of the return operators $O_s J_s$.
