# The linear relation for regular archimedean transfer

`KPArchRegularGraphStatement` allows any finite-dimensional real Lie
group atlas on the pure archimedean covering group $\Gamma$. Write $p$
for its projection, $j$ for the inclusion of the coefficient group and
$\epsilon$ for the fixed genuine character. The domain consists of smooth
compactly supported tests $b$ satisfying
$b(j(a)x)=\epsilon(a)^{-1}b(x)$, with $p(x)$ regular semisimple at every
infinite place for every $x$ in the closed support of $b$.

The pairs $(b,u)$ with $b$ in this domain and $u$ an ordinary smooth
compactly supported kernel equal to `kpArchRegularPullback C b.val`
form a complex submodule. Each $b$ in the domain has exactly one partner.
For every smooth compactly supported anti-genuine $b$, even with singular
projections in its support, this submodule contains the pairs
$$
d_m(x)=c_m(p(x))b(x),\qquad
u_m(g)=c_m(g^n)\,\operatorname{kpArchRegularPullback}(C,b)(g),
$$
where $c_m$ is `kpArchRegularCutoff`. Each $d_m$ has support contained in
the support of $b$, and its pairing against any locally integrable
density for any Borel Haar measure converges to that of $b$.

The linear relation is designed for character comparison. It combines
the matrix coordinate criterion for smoothness with the regular-support
transfer and projected Weyl cutoffs. Its convergence assertion concerns
individual densities on the covering group.
