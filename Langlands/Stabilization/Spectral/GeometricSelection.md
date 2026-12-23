# Selection under an algebraic twist

`GeometricSelectionStatement` gives the concrete meaning of `IsInvariantLabel` for an algebraic twist. The motivation is the choice of invariant infinitesimal and outside Hecke characters in Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1205.

Let $G$ be connected reductive over a number field. Suppose $\theta$ on $G(\mathbb A)$ is induced by a group scheme automorphism and $\chi$ is a continuous circle-valued character. Membership in the away subgroup is preserved and reflected by $\theta$. At infinity there is a smooth automorphism $\sigma$ with smooth inverse lifting $\theta$ through the inclusion of the infinite factor. The restriction of $\chi$ to that factor is smooth. The inverse differential of $\sigma$ extends to an algebra automorphism $\varphi$ of the complex enveloping algebra, preserving the center.

For these maps the two equations

$$
c(\theta g)=\chi(g)c(g),\qquad
\nu(\operatorname{shift}_{d\chi}(\varphi z))=\nu(z)
$$

for all away points $g$ and central elements $z$ are equivalent to `IsInvariantLabel`. In particular the quantification over compatible lifts and center-preserving endomorphisms in `CompatibleInfinitesimal` has witnesses, and one such choice suffices to test the condition.

Suppose in addition that $\theta$ preserves and reflects membership in the outside level and $\chi$ is trivial on that level. Let $\rho$ be any norm-preserving representation on a complex Hilbert space with a unitary $U$ satisfying

$$
\rho(a\theta(g)a^{-1})U=\chi(g)U\rho(g).
$$

At an invariant label an isotypic part belongs to the selection if and only if its image under $U$ does. The unitary also maps the closed span of all selected parts onto itself. This includes the covariance convention for both the normalized main action and the proper terms. Individual selected isotypic parts may be permuted.
