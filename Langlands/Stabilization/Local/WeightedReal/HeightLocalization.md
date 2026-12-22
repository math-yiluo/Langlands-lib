# Localization of height coefficients and almost compact tests

This is an analytic implication underlying Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. I, V.1.2, pp. 468–471 and Waldspurger, *La formule des traces
locale tordue*, arXiv:1205.1100v2, §6.4, especially (6). In the latter
the smooth cutoff acts by its value on the projection of the Levi height.
Here the tests on the original manifold are arbitrary complex smooth tests
of compact support. No finiteness condition under a compact subgroup is used.

Let $H:M\to B$ be a smooth map on a Hausdorff second countable real
manifold, $A$ a Euclidean space, $B$ a finite dimensional real normed space
and $p:A\to B$ continuous. Write $J_f$ for a linear family of Schwartz
functions of $v\in A$ indexed by $f\in D(M)$. Use the volume and Fourier
conventions of `HeightFourier`. Put $e(t)=\exp(2\pi i t)$ and

$$
 C_f(X)=\int_A e(-\langle v,X\rangle)J_f(v)\,dv.
$$

`HeightModulation` requires, for each real covector $\xi$ of $B$, a
translation $u\in A$ and a constant $c$ such that

$$
 c\,e(\langle u,X\rangle)=\exp(i\xi(pX)),\qquad
 J_{\exp(i\xi\circ H) f}(v)=c\,J_f(v+u).
$$

For $pX=p_0+PX$ the first equation takes $c=\exp(i\xi(p_0))$ and
$2\pi\langle u,\cdot\rangle=\xi\circ P$. This explains both the phase
and the change between radians and the Fourier coordinate. The second
equation is an assumption on the family, as is continuity of each
$f\mapsto C_f(X)$ for `testTopology`.

Under these hypotheses `HeightLocalizationStatement` asserts that $C_f$
is Schwartz, that $p(\operatorname{supp} C_f)\subset H(\operatorname{supp} f)$
for closed supports, and that for every smooth $b:B\to\mathbb C$,

$$
 C_{(b\circ H)f}(X)=b(pX)C_f(X).
$$

The compact case is also stated with `multiplyByCutoff`. For each $X$ there
is a unique continuous complex linear extension $L_X$ to `almostCompact`
with `almostCompactTopology`. For every almost compact $g$ and every
compactly supported smooth $b$ it satisfies
$C_{(b\circ H)g}(X)=b(pX)L_X(g)$. Thus any such $b$ with $b(pX)=1$
computes the extension. Establishing the spectral hypotheses for a
particular weighted trace requires separate representation theory.
