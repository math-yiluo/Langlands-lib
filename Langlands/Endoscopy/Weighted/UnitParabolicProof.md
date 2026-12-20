# The normalized constant term of the twisted unit: proof

`Langlands.Endoscopy.Weighted.Unramified.unitParabolic` proves
[`UnitParabolicStatement`](UnitParabolic.md), the test calculation of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.1, together with its use in weighted parabolic descent. It is the
conjunction of `parabolicVolume`, `parabolicUnit` and `unitDescent`, which
prove `ParabolicVolumeStatement`, `ParabolicUnitStatement` and
`UnitDescentStatement`. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Notation

For an ordinary form $R$ write $K$ for `R.measure.K`, $\delta$ for
`R.point` and $K\delta$ for `R.coset`, the image of $K$ under the chart
$g\mapsto g\delta$. For a `UnitChart` $Q$ from $R$ to a Levi form $T$ write
$K_M$, $\delta_M$ and $K_M\delta_M$ for the corresponding data of $T$, and
$i$, $j$, $U$, $du$, $dk$, $\operatorname{ad}_U$ and $\delta_Q^{1/2}$ (the
field `root`) for the data of the parabolic chart `Q.P`. Let
$U_K=U\cap K$, the preimage of $K$ under the inclusion of $U$. The field
`Q.compact` identifies the compact subgroup of the chart with $K$.

## Coset lemmas

These hold for any ordinary form $R$.

* `Ordinary.left_point_mem_coset_iff`: $g\delta\in K\delta$ iff $g\in K$,
  since the chart at $\delta$ is injective.
* `Ordinary.left_mem_coset_iff_of_origin_mem`: for $p=a\delta$ with $a\in K$,
  $gp=(ga)\delta$, so $gp\in K\delta$ iff $g\in K$.
* `Ordinary.ad_point_mem_iff`: $\operatorname{ad}(\delta)(x)\in K$ iff
  $x\in K$. This is `Ordinary.normalizes`, the equality
  $\operatorname{ad}(\delta)(K)=K$ of subgroups, together with the
  injectivity of $\operatorname{ad}(\delta)$.
* `Ordinary.ad_mem_iff`: the same holds for every $p=a\delta\in K\delta$,
  because $\operatorname{ad}(a\delta)(x)=a\,\operatorname{ad}(\delta)(x)\,a^{-1}$
  (`TwistedSpace.ad_left`) and $a\in K$.
* `Ordinary.conj_mem_coset_iff_via_chart`: for $k\in K$, the right conjugate
  $k^{-1}pk$ lies in $K\delta$ iff $p$ does. In the chart,
  $k^{-1}(g\delta)k=(k^{-1}g\,\operatorname{ad}(\delta)(k))\delta$
  (`TwistedSpace.conj_chart`), and $k^{-1}$ and
  $\operatorname{ad}(\delta)(k)$ lie in $K$.

## Membership

Let $Q$ be a `UnitChart`.

* `UnitChart.mul_mem_iff`: $i(m)v\in K$ iff $m\in K_M$ and $v\in K$, for
  $m\in M$ and $v\in U$. One direction is the field `projection`, which
  gives $i(m)\in K$, followed by `intersection`, which gives $m\in K_M$;
  then $v=i(m)^{-1}(i(m)v)\in K$. The other direction is closure of $K$
  under products.
* `UnitChart.j_mem_coset`: $j$ maps $K_M\delta_M$ into $K\delta$. For
  $y=m\delta_M$ we have $j(y)=i(m)j(\delta_M)$ (field `left`), and
  $j(\delta_M)\in K\delta$ is the field `origin`.
* `UnitChart.right_mem_coset_iff`: $j(y)u\in K\delta$ iff
  $y\in K_M\delta_M$ and $u\in U_K$. Write $y=m\delta_M$ and
  $p=j(\delta_M)$. Then
  $$
   j(y)u=i(m)\,p\,u=\bigl(i(m)\operatorname{ad}(p)(u)\bigr)p,
  $$
  using `left`, `TwistedSpace.commute` and
  `TwistedSpace.right_eq_left_ad`. Since $p\in K\delta$ this lies in
  $K\delta$ iff $i(m)\operatorname{ad}(p)(u)\in K$. Here
  $\operatorname{ad}(p)(u)=\operatorname{ad}_U(\delta_M)(u)$ lies in $U$
  (field `restrict`), so `UnitChart.mul_mem_iff` applies, and
  $\operatorname{ad}(p)(u)\in K$ iff $u\in K$ by `Ordinary.ad_mem_iff`.
* `UnitChart.conj_right_mem_coset_iff` is the third conclusion of
  `ParabolicVolumeStatement`:
  $$
   k^{-1}j(y)uk\in K\delta\iff y\in K_M\delta_M\ \text{and}\ u\in U_K
   \qquad(u\in U,\ k\in K).
  $$
  It follows from the two previous results and
  `Ordinary.conj_mem_coset_iff_via_chart`.

## Volume and modulus

The ambient group is second countable, so multiplication on it is
measurable (`ContinuousMul.measurableMul₂`). Then the Iwasawa coordinate
map $(m,u,k)\mapsto i(m)uk$ is measurable on the product σ-algebra of
$M\times U\times K$ (`UnitChart.measurable_iwasawa`). Measurability is
needed because Mathlib's `Measure.map` along a map that is not almost
everywhere measurable is not the pushforward.

* `UnitChart.iwasawa_preimage`: the preimage of $K$ under this map is
  $K_M\times U_K\times K$. Indeed $i(m)uk\in K$ iff $i(m)u\in K$ because
  $k\in K$, and `UnitChart.mul_mem_iff` splits the last condition.
* `UnitChart.volume_mul`: $du(U_K)\,dk(K)=1$. The field `iwasawa` states
  that $dg$ is the pushforward of $dm\times du\times dk$. Evaluating at
  the open, hence measurable, set $K$ gives
  $$
   1=dg(K)=dm(K_M)\,du(U_K)\,dk(K)=du(U_K)\,dk(K)
  $$
  by `Measure.map_apply` and `Measure.prod_prod`. The latter needs only the
  second factor to be s-finite; $du\times dk$ is s-finite because $du$ and
  $dk$ are. Finally $dm(K_M)=1$ is the normalization of $T$.
* `UnitChart.root_eq_one`: $\delta_Q^{1/2}(y)=1$ for $y\in K_M\delta_M$.
  The product identity gives $0<du(U_K)<\infty$. Since $j(y)\in K\delta$
  (`UnitChart.j_mem_coset`), $\operatorname{ad}(j(y))$ preserves $K$
  (`Ordinary.ad_mem_iff`), so the preimage of $U_K$ under
  $\operatorname{ad}_U(y)$ is $U_K$. The map $\operatorname{ad}_U(y)$ is
  measurable: its composite with the inclusion is
  $\operatorname{ad}(j(y))$ restricted to $U$, which is continuous by
  `TwistedSpace.continuousAd`. Evaluating the field `modulus` at $U_K$
  gives
  $$
   du(U_K)=\delta_Q^{1/2}(y)^{-2}\,du(U_K),
  $$
  so $\delta_Q^{1/2}(y)^{-2}=1$ (`ENNReal.mul_eq_right`). As
  $\delta_Q^{1/2}(y)$ is a nonnegative real, it equals $1$.

`parabolicVolume` collects `UnitChart.volume_mul`,
`UnitChart.root_eq_one` and `UnitChart.conj_right_mem_coset_iff`.

## The unit

`parabolicUnit`: let $R$ be an ordinary form whose ambient group is
Hausdorff and second countable and whose twisted space is topological.
`unitTest`, the first part of `UnitEvaluationStatement`, gives a twisted
unit with subgroup $K$ and origin $\delta$. Its test is
$\mathbf 1_{K\delta}$, which is locally constant and compactly supported.
This gives the Schwartz–Bruhat test $f$ with underlying function
$\mathbf 1_{K\delta}$.

Let $Q$ be a `UnitChart` and $\omega$ a character trivial on $K$. Then
$\omega(k)=1$ for every $k$ in the compact factor. The normalized constant
term is
$$
 f_Q(y)=\delta_Q^{1/2}(y)\int_{U\times K}\omega(k)
   \mathbf 1_{K\delta}(k^{-1}j(y)uk)\,du\,dk.
$$
* If $y\in K_M\delta_M$, the membership test shows that the integrand is
  the indicator of the measurable set $U_K\times K$. The integral is
  $(du\times dk)(U_K\times K)=du(U_K)\,dk(K)=1$
  (`integral_indicator_const`, `Measure.prod_prod`), and
  $\delta_Q^{1/2}(y)=1$. So $f_Q(y)=1$.
* Otherwise the membership test shows that the integrand vanishes, so
  $f_Q(y)=0$.

Hence $f_Q=\mathbf 1_{K_M\delta_M}$.

## Descent at the unit

`unitDescent`: let $D$ be a `WeightedDescent` satisfying
`WeightedDescent.ParabolicRows`. Fix an ambient row $H$ and an intermediate
Levi $L$. The row supplies topologies, the ambient form $R$ of the left
side, charts $Q_{L'}$ from $R$ to the partner forms and a character
$\omega$ trivial on $K$. Apply `parabolicUnit` to $R$ and take the test $f$
it provides. For each generator $\gamma$, the row identity at $f$ gives
$$
 R.r(\gamma^L)=R.J(\mathbf 1_{K\delta})(\gamma^L)
 =\sum_{L'}d_M^H(L,L')\,J_M^{L'}\bigl(\gamma,f_{Q_{L'}}\bigr)
 =\sum_{L'}d_M^H(L,L')\,r_{L'}(\gamma),
$$
since $f_{Q_{L'}}=\mathbf 1_{K_{L'}\delta_{L'}}$ for every partner. Here
$\gamma^L$ is the induced distribution and $r_{L'}$ is the unit
evaluation `Ordinary.r` of the partner form. Both sides are complex linear
in $\gamma$: the left side is the composite of `Ordinary.r` with the
induction map, and the right side is a linear combination of the forms
$r_{L'}$. They agree on the generators, so they agree on their span
(`LinearMap.eqOn_span`). This is `WeightedDescent.Descends`.
