# Detecting compact classes in the real orbital quotient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.13 (3), printed p. 1084, and IX.5.14, p. 1085, after (4) and (5). The step formalized here takes an almost compact class with compact orbital support to a class represented by a compact test. The statement includes the converse and identifies the inclusion on finite translates.

Work in a twisted chart of a real group scheme, with twisting automorphism $\alpha$ and orbital data `D`. `realFiniteTests` uses the smooth compact tests whose translates by `r` lie in a finite-dimensional complex subspace. For bi-finiteness take `r` indexed by the product of the left and right compact groups. Use the fixed Haar coordinate $1$ and the regular source forms `realSourceForm`, with $\omega$ and the measures of `D`. Thus the class of $g$ is detected by the integrals of $\omega(y)g(y^{-1}p\alpha(y))$ on the quotient by the full twisted centralizer with the source convention for an incompatible character. `OrbitalStatement` supplies convergence for compact tests.

Let $H_i(x)=a_i+\log|\chi_i(x)|$ with invariant rational characters $\chi_i$. Assume $H$ is smooth and $H(r_k x)=H(x)$. Take the almost compact quotient `realIac` defined by all smooth compact cutoffs in $H$. There is a unique linear map $j$ as in `RealCompactSupportStatement` with $j([g])=[g]_{ac}$, and it is injective. Its values lie in `finiteHeightQuotient`, the image of the almost compact tests with finite translates.

For any almost compact $f$ with finite translates, $[f]_{ac}\in\operatorname{range}(j)$ if and only if `RealOrbitSupport D f` holds. Explicitly, for some compact $C$, every regular $p$ satisfies

$$\left(\forall y,\ y^{-1}p\alpha(y)\notin C\right)\quad\Longrightarrow\quad I(p,f)=0.$$

Only regular orbital integrals enter this criterion. In IX.5.14 the support bound on the compact weighted distributions is used to supply such vanishing. The criterion itself makes no assertion about the support of a weighted distribution.
