# A lattice test for an ordinary Whittaker coefficient

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Appendix D.4, pp. 188–189, uses the relation
between a regular nilpotent coefficient and a Whittaker model. An ingredient
in residual characteristic two is the finite character comparison of
S. Varma, *On a result of Moeglin and Waldspurger in residual characteristic
2*, Lemma 5 (a)–(c), PDF pp. 8–10. `LatticeTestStatement` isolates its
averaging and Fourier calculation under explicit conjugation hypotheses.

Let $B$ be a self-dual complex bicharacter on an additive topological
group $Y$ with Borel additive Haar measure $dY$. Let $L$ be a compact open
additive subgroup in the source of a local homeomorphism $e$ into a
Hausdorff topological group $G$. Fix $z\in Y$ and put

$$w(x)=\operatorname{vol}(L)^{-1}B(-z,x).$$

In the Lie algebra application $B(y,x)=\psi(\beta(y,x))$. Thus the negative
sign in $w$ corresponds to the inverse character with the positive Fourier
kernel. `dualCell` denotes $z+L^\perp$ for this bicharacter.

`CommonPhase` requires a test $f$ supported in $e(L)$ and representatives
$a_i\in G$ indexed by a finite group $R$. Each conjugation by $a_i$
preserves membership in $e(L)$ in both directions. For each $x\in L$,
write $e(u_i)=a_i e(x)a_i^{-1}$ with $u_i\in L$. There is a character
$\chi_x$ of $R$ such that

$$f(e(u_i))=\chi_x(i) f(e(x)),\qquad w(u_i)=\chi_x(i)w(x).$$

Where $\chi_x$ is trivial one requires $f(e(x))=w(x)$. The representatives
need not respect multiplication. In the special case of pointwise agreement
on the lattice one can take the trivial group and the identity representative.

The conclusion supplies a Schwartz–Bruhat test $\varphi$ supported in $L$
and a Schwartz–Bruhat test $b$ supported in $e(L)$, with $b(e(x))=\varphi(x)$
on the chart source, such that

$$\widehat\varphi=\mathbf 1_{z+L^\perp},\qquad D(f)=D(b)$$

for every conjugation-invariant distribution $D$ on $G$. The hypotheses
leave the construction of the compact characters, their conjugation law
and the geometry and measure of the orbital intersection with the dual
cell to the application.
