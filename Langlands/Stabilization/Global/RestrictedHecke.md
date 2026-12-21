# Restricted products of symmetric Hecke tests

The compatible families of Arthur, *The Endoscopic Classification of Representations*, §3.4, (3.4.11), pp. 150–151, and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, v5, §4.3, p. 95, use sums of decomposable tests. `RestrictedHeckeStatement` gives the finite-place decomposition of one symmetric Hecke space used in passing from local to global matching. All archimedean coordinates remain together, since smoothness in those coordinates alone would not imply an algebraic tensor decomposition among them.

The inputs are the one-place results `PlaceTestsStatement`, `FiniteSlicesStatement`, `StandardModel.FinitePlaceProductStatement` and the uniform level result `HeckeLevelsStatement`. The open subgroups $L_p$ give compatible levels and satisfy `Covers`, meaning that on any compact adelic set all components lie in $L_p$ outside a single finite set. The central subgroup is closed under taking the infinite part and under separating out any finite place, and the twist respects the latter operation.

For each symmetric test $f$ there is a finite set $V$ of finite places such that for every finite $S\supseteq V$, $f$ is in the complex span of symmetric Hecke tests of the form
$$
 u(x_\infty)\prod_{p\in S}v_p(x_p)\,b^S(x).
$$
Here $u$ belongs to the span of joint infinite slices and $v_p$ to the span of local slices. To define $b^S(x)$, look for a central shift $z$ with trivial components at infinity and on $S$, such that $x_pz_p^{-1}\in L_p$ elsewhere. If there is no such shift the value is zero. Otherwise `outsideValue` takes $\chi(z)^{-1}$ for a chosen shift. For the trivial central subgroup this is exactly the characteristic function of the outside level. The definition uses no measure scaling. The assertion of spanning only uses products belonging to the given symmetric space. It makes no assertion that every choice of local factors produces such a test or that the outside value by itself is independent of choices for arbitrary levels.
