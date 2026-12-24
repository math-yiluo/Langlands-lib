# One finite set of spectral pairs for a bounded family of tests

`HeckeShellTypesStatement` concerns the grouping of traces by $t=\|\operatorname{Im}\nu\|$ in Arthur, *The Endoscopic Classification of Representations*, §3.2, (3.2.3), pp. 134–135. Its source is the finite-label condition of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.3 (iii), pp. 1207–1208, formalized as `AdelicSpectrum.FiniteLabels`. The statement translates the compact type and level in that condition into a bound on Hecke tests.

Fix a test chart, semi-finite coefficients $d$, and $V$ containing the ramified places. Given a Hecke bound $b$ and $R\in\mathbb R$, the statement asks for a finite set of pairs $(\nu,c)$ containing all those with imaginary size at most $R$ and nonzero trace of the part at $(\nu,c)$ on some test satisfying $b$. The same set works for every such test. The spherical character $c$ is taken outside $V$. The statement imposes no unit condition there.

## Detection at infinity

For the set $B$ of bounded tests, consider the vectors
$$
 u_k(f,x)= f(k^{-1}x),\qquad (f,x)\in B\times G(\mathbb A),
$$
where $k$ is embedded from the infinite compact. The functions of $k$ at all these arguments lie in a common finite-dimensional coefficient space by the bound and the compact identification of the chart. The row and column span lemma in `HeckeTestChart` therefore makes the span of the $u_k$ finite-dimensional. `model` realizes this span in coordinates with the action sending $u_l$ to $u_{kl}$. The resulting compact type need not be irreducible.

For any fixed $f\in B$ and vector $x$ in an adelic representation, `relation_integrated` transports the linear relations among the $u_k$ to those among the translates of the integrated vector. It tests against continuous linear functionals, changes variables by left translation in the weak integral, and uses separation by the dual. A nonzero character value forces a nonzero integrated vector for some $x$. The resulting map on the cyclic span is a nonzero intertwiner by `Model.intertwiner`. Thus `infinite_type` detects every such representation with the same compact type.

## Detection at the displayed places

`finite_level` intersects the two pullbacks of the level of $b$ along the finite projection and the finite projection after the inverse twist. This open subgroup of the displayed finite group is compact because its image is closed in the adelic group and lies inside the compact image of the finite compact. Its elements act trivially from both sides on the bounded tests. The inverse twist in the second pullback converts twisted right invariance into ordinary right invariance.

By `nonzero_part`, a nonzero trace of a part supplies a constituent with nonzero coefficient in that part and nonzero character value on the given test. This follows by expanding the trace and ruling out a sum of zero terms. These two detection results allow one to use X.5.3 (iii) with the positive bound $\max(1,R)$. Finally, `finite_shell` deduces uniform finite support at any fixed $t$ from the statement by taking the inverse image under the injection that forgets the equation defining the shell.
