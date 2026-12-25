# Proof of the finite outer sum for centralizer descent

`Langlands.Endoscopy.Weighted.Unramified.outerQuotient` proves
[`OuterQuotientStatement`](OuterQuotient.md), the integration lemma for the
outer variable in the descent of Arthur, *The local behaviour of weighted
orbital integrals*, §6, pp. 250–251, used for the moving orbital integrals of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–196. The proof follows the argument sketched on the page of the
statement. It first proves five general lemmas in the namespace
`Langlands.QuotientIntegration` and then transports the inner quotient.

Throughout, $K$ is a compact open subgroup of $G$, $H\backslash G$ is the space
of cosets $Hg$, and $V_g=HgK\subset H\backslash G$ is the image of $gK$
(`cosetImage H K g`). These sets are open, compact and either equal or disjoint
([`QuotientCosetSum`](../../Analysis/Local/QuotientCosetSum.md)).

## Choice of the representatives

`exists_finset_cosetImage_cover` chooses $T$ from $H$, $K$ and the compact set
$S$ alone. Each $p\in S$ has a chosen representative $x_p$ with $Hx_p=p$, and
$V_{x_p}$ is an open neighbourhood of $p$. Compactness gives a finite set
$t\subset S$ with $S\subset\bigcup_{p\in t}V_{x_p}$. The finite, hence compact,
set $T_0=\{x_p : p\in t\}$ is then given to
`exists_finset_pairwiseDisjoint_cosetImage` with admissible representatives
$\{g : Hg\in S\}$. This yields a finite $T$ with $Hg\in S$ for $g\in T$,
pairwise disjoint $V_g$, and some $V_x$ containing $Hx_p$ for each $p\in t$.
Since $Hx_p\in V_{x_p}$, `cosetImage_eq_or_disjoint` gives $V_x=V_{x_p}$, so the
$V_x$ with $x\in T$ cover $S$.

## Fibers over a coset image

Let $Z\le H$ and let $f$ be a function on $Z\backslash G$ invariant under right
translation by $K$. For $g\in G$ the fiber over $Hg$ is the function
$(Z\cap H)h\mapsto f(Zhg)$ on $(Z\cap H)\backslash H$
(`relativeLeftQuotientMap Z H g`).

- `exists_relativeLeftQuotientMap_eq_of_mem_cosetImage`: if $Hg'\in V_g$, there
  is $h\in H$ with $k=g^{-1}hg'\in K$. For $l\in H$ one has
  $lg'=(lh^{-1})g\,k$, so $f(Zlg')=f(Zlh^{-1}g)$. The fiber over $Hg'$ is
  the fiber over $Hg$ composed with right translation by $h^{-1}$.
- `relativeLeftQuotientMap_eq_zero_of_not_mem`: if $f$ is supported over a set
  $U\subset H\backslash G$ and $Hg\notin U$, the fiber over $Hg$ vanishes, since
  $Zhg$ lies over $Hg$.
- `sum_indicator_cosetImage_apply` evaluates
  $\sum_{g\in T}c_g\mathbf 1_{V_g}$ at $Hg'$ when the $V_g$ are pairwise
  disjoint. The value is $c_g$ if $Hg'\in V_g$ and $0$ if $Hg'$ lies in no
  $V_g$.

## Integration in stages over finitely many cosets

`integrable_and_integral_eq_sum_cosetImage_in_stages` has the hypotheses of
`quotientIntegralSupport` in
[`QuotientIntegralSupport`](../../Analysis/Local/QuotientIntegralSupport.md),
with the single image of $K$ replaced by finitely many pairwise disjoint
$V_g$, $g\in T$. Thus $Z\le H$ are closed, the measures on $Z$, $H$,
$Z\cap H$ and on the three quotients are compatible, and the measure on
$Z\cap H$ maps to the one on $Z$. Let $f$ be strongly measurable, right
$K$ invariant and supported over $\bigcup_{g\in T}V_g$. Write $\nu_Z$,
$\nu_H$ and $\nu_{ZH}$ for the quotient measures. The lemma states

$$
f\in L^1(\nu_Z)\iff \text{every fiber over } Hg,\ g\in T,\ \text{lies in } L^1(\nu_{ZH}),
$$

and, if $f$ is integrable,

$$
\int_{Z\backslash G}f\,d\nu_Z=\sum_{g\in T}\nu_H(V_g)\int_{(Z\cap H)\backslash H}f(Zhg)\,d\nu_{ZH}.
$$

Put $a_g=\int^-\lVert f(Zhg)\rVert\,d\nu_{ZH}$ and
$A=\sum_{g\in T}a_g\mathbf 1_{V_g}$. Right translations preserve $\nu_{ZH}$ by
compatibility. With the two fiber lemmas and the evaluation lemma this gives
$A(Hg')=\int^-\lVert f(Zhg')\rVert\,d\nu_{ZH}$ for every $g'\in G$. By
`IsCompatible.integrable_in_stages_iff` in
[`QuotientOrbitalInStages`](../../Analysis/Local/QuotientOrbitalInStages.md), $f$
is integrable if and only if $\int^-A\,d\nu_H=\sum_{g\in T}a_g\,\nu_H(V_g)$ is
finite. Each $V_g$ is a nonempty compact open set, so
`IsCompatible.measure_pos_lt_top` in
[`QuotientMass`](../../Analysis/Local/QuotientMass.md) gives
$0<\nu_H(V_g)<\infty$. Hence finiteness holds if and only if every $a_g$ is
finite. The fibers are strongly measurable because the fiber maps are
continuous, so $a_g<\infty$ is integrability of the fiber over $Hg$. For the
integral put $b_g=\int f(Zhg)\,d\nu_{ZH}$ and
$B=\sum_{g\in T}b_g\mathbf 1_{V_g}$. As before $B(Hg')$ is the fiber integral
over $Hg'$. `IsCompatible.integral_in_stages` gives
$\int f\,d\nu_Z=\int B\,d\nu_H$, and the integral of the finite sum of
indicators of sets of finite mass is $\sum_{g\in T}\nu_H(V_g)\,b_g$.

## Transport of the inner quotient

In the proof of `outerQuotient`, the structure `OuterMeasures` supplies
$e:D\simeq H$ carrying the Haar measure of $D$ to the one in the outer orbit
measure. It also supplies $i:A\simeq Z$ carrying the measure of the inner orbit
measure on $A$ to the one on $Z$, with $i(x)=e(x)$ in $G$. First
$e(x)\in Z\iff x\in A$. One direction is the compatibility of $i$ and $e$. For
the other, if $e(x)\in Z$, then $a=i^{-1}(e(x))\in A$ satisfies
$e(a)=i(a)=e(x)$, so $x=a\in A$. Hence `subgroupContinuousMulEquiv` restricts
$e$ to $A\simeq Z\cap H$, and `Homeomorph.Quotient.congr` gives a homeomorphism
$e_Q:A\backslash D\to(Z\cap H)\backslash H$ with $e_Q(Ax)=(Z\cap H)e(x)$. By
`isCompatible_map_equiv` in
[`QuotientMeasureEquiv`](../../Analysis/Local/QuotientMeasureEquiv.md), the
pushforward of the inner quotient measure by $e_Q$ is compatible with the Haar
measure of $H$ and the pushforward of the measure on $A$. The composite of the
restriction of $e$ with the identification $Z\cap H\simeq Z$ is $i$, so this
pushforward maps to the measure on $Z$.

The general lemma of the previous section then applies with $\nu_{ZH}$ the
pushforward by $e_Q$. The countability hypotheses hold because $H$ is closed in
the locally compact second countable group $G$. Hence $H$ and $H\backslash G$
are locally compact and second countable. The Haar measure of $H$ and the
regular quotient measure on $H\backslash G$ are then $\sigma$-finite. The
support of $F$ lies over $S$, which the $V_g$, $g\in T$, cover. The fiber
over $Hg$ composed with $e_Q$ is `outerFiber e F g`, because
$e_Q(Ax)=(Z\cap H)e(x)$ for the chosen representative $x$ of $Ax$.
`integrable_map_equiv` and `integral_map_equiv` move integrability and
integrals from the pushforward measure to the inner quotient measure on
$A\backslash D$. Finally the real multiple $\nu_O(V_g)\cdot c$ is rewritten as
the product $c\cdot\nu_O(V_g)$ in $\mathbb C$, as in the statement.
