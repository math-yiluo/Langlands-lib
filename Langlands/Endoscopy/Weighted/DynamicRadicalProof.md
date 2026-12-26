# The contracting radical in a rational twisted parabolic: the proof

`Langlands.Endoscopy.Weighted.Unramified.dynamicRadicalStatement` proves
[`DynamicRadicalStatement`](DynamicRadical.md). It is the pair of
`dynamicContractionStatement`, which proves `DynamicContractionStatement`, and
`dynamicIsolationStatement`, which proves `DynamicIsolationStatement`. These
are the two hypotheses of [`RadicalBound`](RadicalBound.md) in the rational
point topology, for the compact support argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2,
pp. 185–186, and the equisingular comparison of II.4.5, pp. 304–305. The
Lean proof follows the route described on the statement's page. The details
below follow the Lean proof.

Throughout, $F$ is a nonarchimedean local field, $G$ is an affine group over
$F$, $\chi$ is an $F$-cocharacter, and $P$, $M$, $N$ are the rational points of
the dynamic parabolic, centralizer and unipotent subgroups
(`RationalPoint.parabolic`, `RationalPoint.levi`, `RationalPoint.unipotent`).
$G(F)$ carries `rationalPointTopology`.

## Identities in a twisted space

The section `Twisted` proves three identities for any twisted space $B$ over a
group, with $\operatorname{ad}$ the automorphism `TwistedSpace.ad`.

* `left_ad`: $\operatorname{ad}(\delta)(g)\,\delta=\delta\,g$. This is the
  definition of $\operatorname{ad}$ through the two charts.
* `ad_left`: $\operatorname{ad}(x\delta)(g)=x\operatorname{ad}(\delta)(g)x^{-1}$.
  Both sides give the same point in the chart at $x\delta$, because
  $(x\delta)g=x(\delta g)=x\operatorname{ad}(\delta)(g)\delta$ by the
  commutation of the two actions.
* `conj_left`: the conjugate $t^{-1}(m\delta)t$, i.e. `B.conj t (B.left m δ)`,
  equals $\bigl(t^{-1}m\operatorname{ad}(\delta)(t)\bigr)\delta$.

`continuous_mul_of_isTopological` shows that if $B$ is topological, then
multiplication of the group is jointly continuous. For an origin $\delta$ the
left chart $\varphi(g)=g\delta$ is a homeomorphism (`chartHomeomorph`) and
$gh=\varphi^{-1}\bigl(g\cdot\varphi(h)\bigr)$, where the left action is jointly
continuous.

## Coordinates on the rational parabolic

The section `Points` assumes that $G\to\operatorname{Spec}F$ is affine.

* `mul_inv_limit_mem_unipotent`: for $q\in P$ with limit
  $m=$ `RationalPoint.limitHom χ q`, the point $qm^{-1}$ lies in $N$. The
  limit of $qm^{-1}$ is $mm^{-1}=1$, by `RationalPoint.limitHom_leviInclusion`,
  and the kernel of the limit map is $N$ (`RationalPoint.ker_limitHom`).
* `limitHom_unipotent`: the limit of a point of $N$ is $1$, again by
  `RationalPoint.ker_limitHom`.
* `continuous_inv_rationalPoint`: inversion on $G(F)$ is composition with
  the inverse morphism of $G$ (Mathlib's `Hom.inv_def` holds by definition),
  hence continuous by `continuous_rationalPointMap`. This needs no finiteness
  hypothesis on $G$.
* `isClosedEmbedding_unipotent_mul_levi`: if multiplication on $G(F)$ is
  continuous and $F$ is Hausdorff, then $(m,n)\mapsto nm$ is a closed
  embedding $M\times N\to G(F)$. The proof builds a homeomorphism
  $M\times N\simeq P$ with inverse $q\mapsto(m,qm^{-1})$, where $m$ is the
  limit of $q$. The inverse is continuous by
  `Langlands.Aubert.General.continuous_dynamic_limitHom` and the continuity
  of multiplication and inversion. The two composites are the identity by
  the previous two lemmas: the limit of $nm$ is $1\cdot m$. The parabolic
  $P$ is closed (`Langlands.Aubert.General.isClosed_dynamic_parabolic`), so
  its inclusion is a closed embedding.

The statement does not assume that $G$ is of finite type, and
`rationalPoint_isTopologicalGroup` does assume it. The proof therefore takes
continuity of multiplication from the topological twisted space, as above.

## The contraction criterion

`dynamicContractionStatement` takes $a\in F^\times$ with $a^r\to0$ from
`exists_unit_tendsto_pow_zero` and puts $t=\chi(a)$ (`cocharPoint χ a`).
Two facts about the origin $b$ are used, where
$\operatorname{ad}(b)=\theta$ on $G(F)$ and $\chi\theta=\chi$.

* $\operatorname{ad}(b)$ preserves $N$. By `Dynamic.unipotent_le_comap`,
  $\theta$ maps the dynamic unipotent subgroup of $\chi$ into that of
  $\chi\theta=\chi$.
* $\operatorname{ad}(b)(t)=t$. Unfolding `cocharPoint`, $\theta(t)$ is the
  value at $a$ of the cocharacter $\chi\theta=\chi$.

The fields of `ContractingRadical` are then proved as follows, with
$i(y)=e(y)b$.

* `closed`: `isClosed_unipotentPoints`, since $F$ is Hausdorff
  (`BruhatTits.localField_t2Space`).
* `chart`: $n\,i(y)=\varphi(n\,e(y))$, where $\varphi$ is the chart at $b$.
  So the chart map is the composite of the homeomorphism $e\times\mathrm{id}$,
  the closed embedding `isClosedEmbedding_unipotent_mul_levi` and the
  homeomorphism $\varphi$. Continuity of multiplication comes from
  `continuous_mul_of_isTopological`.
* `stable`: by `ad_left`,
  $\operatorname{ad}(i(y))(n)=e(y)\operatorname{ad}(b)(n)e(y)^{-1}$. The
  inner factor lies in $N$ and $e(y)\in M$ normalizes $N$
  (`RationalPoint.levi_le_normalizer_unipotent`).
* `fixed`: by `conj_left` and $\operatorname{ad}(b)(t)=t$, the conjugate of
  $i(y)$ by $t$ is $(t^{-1}e(y)t)b$. Points of $M$ commute with $t$
  (`commute_cocharPoint`), so this is $i(y)$.
* `normalizes`: $t\in M$ (`cocharPoint_mem_centralizer`), and $M$ normalizes
  $N$.
* `contracts`: `eventually_cocharPoint_pow_conj_mem_ambient`.

## The isolation criterion

`eventually_mem_range_identityComponent` is a lemma on closed subgroups. Let
$j:H\to G$ be a closed subgroup with $H$ smooth and affine, and let
$H^0$ be its identity component (`identityComponent`, with inclusion
`identityComponentι`). Then every point of $G(F)$ near $1$ that lies in
$j(H(F))$ is the image of a point of $H^0(F)$. Indeed, the inclusion
$H^0\to H$ is an open immersion, hence smooth, so it is open on rational
points (`smoothRationalPointOpenMap`). Its image $O$ is therefore open in
$H(F)$. Since $j$ is a closed immersion, $H(F)\to G(F)$ is an embedding
(`isEmbedding_rationalPointMap`), and $O$ is the inverse image of an open set
$U$ of $G(F)$. $U$ contains $1$, because $1\in O$. A point of $U$ of the form
$j(h)$ has $h\in O$.

`dynamicIsolationStatement` fixes $y$ over $c$ and the automorphism $\sigma$
of the hypothesis. `exists_smooth_fixed` gives a closed subgroup $j:H\to G$
representing the fixed subgroup of $\sigma$, with $H$ smooth and affine; this
uses characteristic zero and finite type. `Equisingular` applied to this
representative puts the image of $H^0$ in the dynamic centralizer. Take $n$
in the neighbourhood $U$ of the lemma, with $n\in N$ and $n$ in the point
centralizer of $i(y)$. Then $\sigma(n)=n$ by hypothesis, so $n$ lies in the
fixed subgroup, which is the range of $j$. By the lemma, $n$ comes from
$H^0(F)$, so $n\in M$. Finally $M\cap N=\{1\}$
(`RationalPoint.levi_inf_unipotent`), so $n=1$.
