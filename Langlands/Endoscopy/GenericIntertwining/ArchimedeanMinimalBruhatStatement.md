# Whittaker functionals on minimal principal series and the open Bruhat cell

`MinimalWhittakerBruhat` is a consequence of the connected case of Wallach, *Real Reductive Groups II*, Theorem 15.6.1, pp. 393–394. Wallach proves that theorem by Bruhat theory in §15.6.8, pp. 400–405 (PDF pp. 415–420). Here the functional factors through restriction to a specified slice. This module states the result and does not prove it.

## Data and hypotheses

The data are a minimal parabolic pair `B`, a parabolic pair `P`, a Jacquet cell `c` with Whittaker subgroup `U`, a character `χ` of `U`, a Hilbert representation `δ` of the zero Levi subgroup of `P`, a complex exponent `x` of `P`, and a Whittaker functional `Λ` in `Whittaker.functionals U χ (Ind P δ x)`. That is, `Λ` is a linear form on the smooth sections `P.normalizedInductionSmooth δ x` with $\Lambda(\operatorname{Ind}(u)F)=\chi(u)\Lambda(F)$ for $u\in U$. The hypotheses are:

- `GenericCell B P c χ`;
- the pair $P$ is minimal;
- $\delta$ is unitary and irreducible;
- `Λ` is continuous for the smooth topology `P.smoothInductionTopology δ x` of the induced space.
- If $F(n^{-1}k)=0$ for every $n$ in `c.domain`, where $k=\texttt{c.long}$, then $\Lambda(F)=0$.

Call $F$ a *test section* if $n\mapsto F(n^{-1}k)$ on `c.domain` has compact support. This puts no support condition on the restriction to any other open orbit.

## Conclusion

The conclusion has two parts.

1. There is a linear form $\mu$ on the carrier of $\delta$ such that, for every test section $F$, the function `integrand c χ μ F`,
$$
n\longmapsto \mu\bigl(F(n^{-1}k)\bigr)\,\chi(n)^{-1},
$$
is integrable for `c.μ` and its integral is $\Lambda(F)$.
2. If $\Lambda(F)=0$ for every test section $F$, then $\Lambda=0$.

## Reduction to one orbit of the identity component

Let $H=G^\circ$ and let $D={}^0M_P A_P N_P$ be the inducing subgroup. The open cell of the connected group is dense in $H/(H\cap D)$. Its translate by $k$ lies in the clopen part $kHD/D$ of $G/D$. Other such parts can occur. For instance, if $N_B$ is trivial and $D$ has index two, evaluation on the other coset need not be given by any integral over the selected point.

For a section $f$ of the connected induction, put $Ef(khd)$ equal to the value obtained from $f(h)$ by right covariance under $d\in D$, and put it equal to zero outside $kHD$. This is well-defined by covariance under $H\cap D$. It is smooth since on each component the formula uses a fixed right translate and a fixed linear operator. In the compact picture one can take the translates in ${}^0M_P$ since $A_P N_P\subset H$. There are finitely many components, so these translated restrictions give a continuous extension for the smooth topologies. Indeed, compact derivatives transform by fixed adjoint maps on the words of differentiation. Left translation by $n_0\in N_B$ on $f$ corresponds to left translation by $kn_0k^{-1}$ on $Ef$.

For $f(h)=F(kh)$ the last hypothesis gives $\Lambda(F)=\Lambda(Ef)$ by subtraction. The functional $\Lambda\circ E$ on the connected induction is continuous and equivariant for the transported generic character. Split $\delta|_{H\cap{}^0M_P}$ into its finite orthogonal sum of irreducibles and apply the connected theorem to each summand. The resulting inducing forms combine into $\mu$, with the measure transported from `c.μ`. If $\Lambda$ kills every test section, each summand functional vanishes by connected uniqueness, since extension by $E$ preserves the slice. This gives both conclusions without a density assertion on all of $G/D$.

## Relation to the source

Wallach fixes a minimal parabolic pair $(P_0,A_0)$, a generic unitary character $\chi$ of $N_0$ and an irreducible finite-dimensional unitary representation $(\delta,H_\delta)$ of ${}^0M_0$. For $f$ in the compact picture $I^\infty_\delta$, write $f^-_\nu={}_{\bar P_0}f_\nu$ for its extension by covariance under the opposite parabolic $\bar P_0$. The space $U_{\delta,\nu}$ consists of those $f$ for which $f^-_\nu|_{N_0}$ has compact support. Theorem 15.6.1 says that a functional $\lambda\in\mathrm{Wh}_\chi(I^\infty_{\bar P_0,\delta,\nu})$ vanishing on $U_{\delta,\nu}$ is zero. It also associates to each such Whittaker functional, without the vanishing hypothesis, a form $\mu\in H_\delta^*$ satisfying
$$
\lambda(f)=\int_{N_0}\chi(n)^{-1}\mu\bigl(f^-_\nu(n)\bigr)\,dn\qquad (f\in U_{\delta,\nu}).
$$
Wallach notes that the convergence of this integral is clear. Here it is part of the first conclusion.

Wallach's $\mathrm{Wh}_\chi$ consists of continuous functionals on the smooth Fréchet space, which is why `Λ` is assumed continuous for the smooth topology. In the right covariant conventions of `ArchimedeanCuspidalStatement`, $P$ corresponds to $\bar P_0$. With $k=\texttt{c.long}$ and $n=k n_0k^{-1}$, evaluation at $n^{-1}k=k n_0^{-1}$ gives the opposite extension at $n_0$. Thus compact support on `c.domain` is the test defining $U_{\delta,\nu}$. The Haar measure `c.μ` transports to a Haar measure on $N_0$.

Wallach's statement takes $\delta$ finite-dimensional. Here this follows from the hypotheses: the zero Levi subgroup of a minimal pair is compact and $\delta$ is unitary and irreducible.
