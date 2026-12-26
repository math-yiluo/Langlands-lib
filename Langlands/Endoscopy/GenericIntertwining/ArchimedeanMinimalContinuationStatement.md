# Holomorphic continuation of Jacquet integrals for minimal parabolic pairs

`MinimalJacquetContinuation` gives a derived formulation for linear real reductive groups of the case $P=P_0$ of the continuation assertion of Wallach, *Real Reductive Groups II*, Theorem 15.4.1, p. 381. Wallach proves this case in §§15.6.1–15.6.4, pp. 393–398. The formulation here allows several open orbits. This module states the result and does not prove it.

## Data and hypotheses

The data are those of `CuspidalJacquetExistence` in `ArchimedeanCuspidalStatement`: a minimal parabolic pair `B`, a parabolic pair `P`, a Jacquet cell `c` with Whittaker subgroup `U`, and a character `χ` of `U`. The inducing data are a Hilbert representation `δ` of the zero Levi subgroup of `P` and a linear form `μ` on its carrier. The hypotheses are:

- `GenericCell B P c χ`;
- the pair $P$ is minimal;
- $\delta$ is unitary;
- $\delta$ is irreducible.

The inducing form $\mu$ may be any member of $H_\delta^*$, including zero. For a minimal pair the zero Levi subgroup is compact, so the irreducible unitary representation $\delta$ is finite-dimensional. By `GenericCell`, if $kmk^{-1}$ lies in $U$ then $m$ lies in the unipotent radical of $B$. Its intersection with the compact zero Levi is trivial, so the inducing equivariance condition is automatic. Wallach uses the image of the full dual under the Jacquet map in §15.6.2, p. 394, and continues the map on a basis of the dual in §15.6.4, pp. 396–398. In Theorem 15.6.1 the direction is reversed. There a given Whittaker functional on the induced representation determines a form on $H_\delta$ by its open-cell values.

## Conclusion

There is a family $\Omega$ of Whittaker functionals, $\Omega(x)\in\mathrm{Wh}_\chi(\operatorname{Ind}_P\delta_x)$ for every complex exponent $x$, with `EntireJacquet c χ δ μ Ω`. That predicate of `ArchimedeanEntire` asks for two things.

- There is a real $s$ such that, for $x$ in `P.positiveConeTranslate s` and every smooth section $F$ at $x$, the function `integrand c χ μ F`,
$$
n\longmapsto \mu\bigl(F(n^{-1}k)\bigr)\,\chi(n)^{-1}\qquad (k=\texttt{c.long}),
$$
is integrable for `c.μ` and its integral is $\Omega(x)(F)$.
- Along every complex affine line of exponents $z\mapsto p(z)$, every family of smooth sections that is flat, meaning that its restriction to the maximal compact subgroup does not depend on $z$, has an entire scalar function $z\mapsto\Omega(p(z))(f(z))$.

Convergence on a translated cone is part of the conclusion.

## Restriction to the component of the representative

Write $H=G^\circ$. The integral only sees $f(h)=F(kh)$ on $H$, since $k^{-1}Uk=N_B\subset H$. The connected group has the same Lie algebra, split part, roots, $\rho$ and chambers. For a minimal pair its compact Levi is $H\cap{}^0M_P$, the centralizer of the split part in $H\cap K$. Thus $f$ satisfies the connected induction law with the restricted representation. It is smooth by translation and restriction, and its restriction to $H\cap K$ is fixed along any flat family because $k\in K$.

Decompose the restricted finite-dimensional unitary representation as a finite orthogonal sum of irreducibles. Project $f$ to each summand and restrict $\mu$ to it. Apply the connected case to these data with the transported generic character $n_0\mapsto\chi(k n_0 k^{-1})$ and the transported Haar measure. A common translated cone works by taking a maximum of the finitely many bounds. The sum of the continued functionals on the projected restrictions is linear and weakly holomorphic. Left translation by $u\in U$ on $F$ becomes left translation by $k^{-1}uk$ on $f$, giving the required equivariance. This argument needs no determination of a general functional on $G$ by a single cell.

## Relation to the source

Theorem 15.4.1 asserts, for $\nu$ in the chamber of convergence, absolute convergence of the Jacquet integral $J_{P,\sigma,\nu}(\lambda)$, and that $\nu\mapsto J_{P,\sigma,\nu}(\lambda)$ extends to a weakly holomorphic map on $(\mathfrak a_P^*)_{\mathbb C}$. In the case $P=P_0$, $\sigma=\delta$ and $\lambda=\mu$, the first assertion is the first clause of `EntireJacquet` and the second is its second clause, weak holomorphy being tested on flat families in the compact picture. The passage from Wallach's left covariant sections and his chamber $(\mathfrak a_P^*)^-_{\mathbb C}$ to the right covariant sections and positive cones used here is explained in `ArchimedeanCuspidalStatement`.

In Wallach's notation the functionals in the dimension argument are continuous on smooth opposite induction. Corollary 15.6.2, p. 394, deduces
$$
\dim\mathrm{Wh}_\chi(I^\infty_{\bar P_0,\delta,\nu})\leq\dim H_\delta
$$
from Theorem 15.6.1. Lemma 15.6.3 propagates equality from $\nu$ to $\nu+4\rho$. This step uses the algebraic results of §15.5. The dimension argument here applies on the connected group, for each summand. No dimension bound on all Whittaker functionals of a disconnected group is asserted.
