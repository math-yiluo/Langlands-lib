# One parabolic contribution with independent compact subgroups: proof

`relativeParabolic` proves
[RelativeParabolicStatement](RelativeParabolic.md), the parabolic
factorization of a single pair of faces $Q,V$ of the relative weight in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.5, pp. 194–195, following the compact integration of Arthur, *The local
behaviour of weighted orbital integrals*, §6, (6.1)–(6.2), pp. 250–252. It
uses `parabolicIntegral` ([ParabolicIntegralStatement](ParabolicIntegral.md))
and `leviControl` ([LeviControlStatement](LeviControl.md)), and three
properties of the relative weight, proved in this module as private lemmas
from `exists_parabolic_posSet_subset`, `retainedTranslation`,
`union_mem_parabolics` and `faceSpace_le`. These three properties are the
first, third and fourth parts of `RelativeWeightStatement`
([relative weight](RelativeWeight.md)); its expansion, the second part, is not
used.

Notation. $C$ is the pair of height systems $K$ on $G$ and $H$ on $D$, $P$ the
ambient orbit, $\omega=P.\omega\circ j$, $J$ the parabolic measures from the
twisted space $BD$ of $D$ to the Levi space $B_0$ of $N$, with inclusions
$i:N\to D$ and $j_J:Y_0\to Y$, radical $J.U$ and compact subgroup $J.K$.
Write $P_0$ = `chamberAbove R' b Q`, $S_0$ = `chamberAbove R a V` and $\pi$ for
the orthogonal projection onto `faceSpace R' b Q`. Fix the outer
representative $g$ and the function $f$.

## The three properties of the relative weight

- `chamberAbove_mem`: for a root set $R$ and a face $Q$ of $R$ in $a$, the
  chosen chamber `chamberAbove R a Q` is a chamber containing $Q$. The face is
  `posSet R x` for some $x\in a$, `exists_parabolic_posSet_subset` gives a
  chamber containing it, and `Classical.epsilon_spec` transfers this to the
  chosen one.
- `relativeWeight_translate`: if $H'=d+H$ on all chambers of $R$ and
  $K'=\mathrm{pr}_b(d)+K$ on all chambers of $R'$, with $-H,-H'$ positive
  orthogonal sets, the relative weights agree. The retained weights agree by
  `retainedTranslation`. In `relativeChange`, $\pi(K'(P_0)-H'(S_0))$ differs
  from $\pi(K(P_0)-H(S_0))$ by $\pi(\mathrm{pr}_b d)-\pi(d)$, which vanishes
  because `faceSpace R' b Q` lies in $b$ (`faceSpace_le` and
  `Submodule.starProjection_comp_starProjection_of_le`).
- `relativeWeight_restrict`: if $H=H_0$ on the chambers of $R$ containing $V$,
  the relative weight for $H$ equals the retained weight for $H_0$ times $f$ of
  `relativeChange` for $H_0$. The retained weight is the `twistedWeight`, a
  limit of the sums `cM` over the chambers $S$ of the Levi roots of $V$, of
  the modified heights $S\mapsto H(V\cup S)$. Each term only evaluates $H$ at
  $V\cup S$, a chamber containing $V$ by `union_mem_parabolics`, so the sums
  for $H$ and $H_0$ agree term by term. `relativeChange` only evaluates $H$ at
  $S_0$, which contains $V$ by `chamberAbove_mem`.

## The orbit on the centralizer

*Regularity of the data.* The character $P.\omega$ is trivial on the compact
open subgroup $U.K$, hence locally constant, so $\omega$ is continuous. Right
invariance of $K$ under $U.K$ makes $K$ locally constant, so the compact
coefficient
$$
c(k)=f\bigl(\pi(K(j(k)g)(P_0))\bigr),\qquad k\in J.K,
$$
is continuous. The ambient test $P.f$ = `U.test B` is the characteristic
function of the twisted coset of the points `B.left k U.origin` with
$k\in U.K$. This set is compact, as the image of $U.K$, and open, because $B$
is topological, so $P.f$ is locally constant with compact support. Since $B.\mathrm{conj}\,g$ is a homeomorphism of $X$ and the inclusion
of $Y$ is a closed embedding, $\varphi(y)=P.f(B.\mathrm{conj}\,g\,(y))$ (with
$y$ included in $X$) is a Schwartz–Bruhat test on $Y$, denoted `test`. The
first part of `parabolicIntegral`, applied to $J$, $\omega$, $c$ and this test,
shows that `J.compactConstant ω c test` is a Schwartz–Bruhat test on $Y_0$,
denoted `test₀`.

*Invariance under $C.M$.* Let
$v_h(x)$ = `relativeWeight R' R b a (C.K (j x * g)) (C.H x) α (t h) Q V f`.
For $l\in C.M$, `C.shift` gives $d$ with $H(lx)=d+H(x)$ on chambers and
$K(j(l)\,j(x)g)=\mathrm{pr}_b(d)+K(j(x)g)$, and `C.positive` gives the
positivity, so `relativeWeight_translate` yields $v_h(lx)=v_h(x)$.

*The orbit.* The moving orbit `W` on $(D,BD)$ with stabilizer $A$ has point
$j_J(W_0.p(h))$, character $\omega$, test $\varphi$, weight $v_h$ and scalar
$P.\delta$. The stabilizer condition holds because every element of $A$ is
$i(l)$ with $l\in A_0$ (via `J.e` and `J.he`), and
$BD.\mathrm{conj}\,(i(l))\,(j_J(y))=j_J(B_0.\mathrm{conj}\,l\,y)$
(`ParabolicChart.conj_i`); $\omega(i(l))=W_0.\omega(l)=1$ by the character
agreement and `W₀.hω`; the left invariance of $v_h$ under $A\le C.M$ is the
previous paragraph.

## The parabolic structure

`W.Parabolic S J.r.ν` is witnessed by $N$, $Y_0$, $B_0$, $A_0$, $J$, the orbit
$W_0$ with its test replaced by `test₀`, the test $\varphi$ and the
coefficient $c$. The measure, test, character continuity, radical condition
$J.U\le\ker\omega$, continuity of $c$, the identity of `test₀` with
`compactConstant`, the character agreement on the Levi and the cover (the
hypothesis applied to `test₀`) hold by construction or by hypothesis. In
general position near one the point condition and the Jacobian are part of the
hypothesis. It remains to separate the weight: for $r\in N$, $n\in J.U$,
$k\in J.K$ and $x=i(r)nk$,
$$
v_h(x)=W_0.v_h(r)\,c(k).
$$
Since $J.K\le\kappa$ (first part of `OnFace`), `C.innerRight` gives
$H(x)=H(i(r)n)$, and $j(x)g=j(i(r)n)\,(j(k)g)$. The second part of `OnFace` at
$(r,n)$ says that $H(i(r)n)=H(i(r))$ on the chambers containing $V$, so
`relativeWeight_restrict` replaces $H(i(r)n)$ by $H(i(r))$. The retained
weight for $H(i(r))$ is $W_0.v_h(r)$ by the hypothesis on the weight. For the
argument of $f$, with $y=i(r)n$, the parts of `OnFace` at $P_0\supseteq Q$ and
$S_0\supseteq V$ give
$$
\pi K(j(y)j(k)g)(P_0)=\pi K(j(y))(P_0)+\pi K(j(k)g)(P_0),\quad
\pi K(j(y))(P_0)=\pi H(y)(S_0)=\pi H(i(r))(S_0),
$$
so `relativeChange` equals $\pi K(j(k)g)(P_0)$ and its value under $f$ is
$c(k)$. The identity holds at every point, not only where the test is nonzero.

## Integrability

Let $\rho(k)=g^{-1}j(k)g$ and let $L=\kappa\cap\rho^{-1}(U.K)$, an open
subgroup of $D$, compact as a closed subset of the compact $\kappa$. For
$k\in L$:

- $\omega(k)=P.\omega(g)^{-1}P.\omega(j(k))P.\omega(g)=P.\omega(\rho(k))=1$,
  since $\mathbb C^\times$ is commutative and $P.\omega$ is trivial on $U.K$;
- $\varphi(BD.\mathrm{conj}\,k\,y)=\varphi(y)$, by the equivariance of the
  inclusion, $j(k)g=g\rho(k)$ and `TwistedUnit.test_conj`;
- $v_h(mxk)=v_h(x)$ for $m\in C.M$: left invariance under $C.M$, then
  `C.innerRight` for $k\in\kappa$ and `C.right` for $\rho(k)\in U.K$, as
  $j(xk)g=(j(x)g)\rho(k)$.

In general position near one the hypothesis gives `LeviControl` at the point
$j_J(W_0.p(h))$ with character $\omega$, the subgroup $C.M$ and the measure
`J.r.ν`, so the second part of `leviControl` gives integrability of
`W.integrand h` for `J.r.ν`. Its scalar is $P.\delta$ by construction. Hence
`W.integrand` belongs to `parabolicTerms S A J.r.ν P.δ`.

## Identification with the relative integrand

At $q\in A\backslash D$ with representative $x$ = `q.out`, `W.integrand h q`
equals $\varphi(BD.\mathrm{conj}\,x\,(j_J(W_0.p(h))))\,\omega(x)\,v_h(x)$
(`Quotient.out_eq`). The equivariance of the inclusion and `TwistedSpace.conj_mul`
turn the first factor into
$P.f(B.\mathrm{conj}\,(j(x)g)\,(j_J(W_0.p(h))))$, and in general position near
one the hypothesis identifies $j_J(W_0.p(h))$, included in $X$, with
$P.p(h)$. The result is `relativeIntegrand P C g A Q V f α t h q`.
