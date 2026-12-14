# Finite positive rectangles in orbit coordinates

Let $j:K\to H$ be an injective continuous homomorphism, and $p:H\to X$
a continuous map whose fibers are the left $j(K)$-orbits. With a section
$c$ on the range, `sectionRectangle` imposes the two conditions
$$
p(y)\in W,\qquad y c(p(y))^{-1}\in j(E).
$$
Over $W$ in the range this is an `IsOrbitRectangle`, since substituting
$y=j(k)c(x)$ reduces the second condition to $k\in E$.

`exists_positive_orbitRectangle` assumes nonzero measures $μ,κ,ξ$ on
$H,K,X$, finite on compact sets, with the range of $p$ conull for $ξ$.
Here $H$ is a second countable locally compact Hausdorff group with Borel
sets, $X$ is Hausdorff with Borel sets, and $K$ is locally compact and
sigma compact. Take a measurable section by `exists_measurable_orbit_section`.
For compact exhaustions $E_n$ of $K$ and $L_n$ of $H$, use
$W_n=p(L_n)\cap c^{-1}(L_n)$. The resulting measurable rectangles $R_n$
lie in the compact sets $j(E_n)L_n$. The $W_n$ exhaust the range because
$c(x)$ eventually lies in $L_n$. The fiber hypothesis puts every group
element in some $R_n$. By monotonicity and countable subadditivity, all
three masses are positive and finite at a common index.

`exists_normalized_orbitRectangle` rescales an s-finite bi-invariant $κ$
by $μ(R)/(κ(E)ξ(W))$. This gives the rectangle identity, retains both
invariances, and keeps any given finite-measure fundamental domain for a
subgroup a finite-measure fundamental domain. The rescaling argument
does not compute its new mass explicitly in terms of arithmetic data.
