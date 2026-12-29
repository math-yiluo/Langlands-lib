# Closed points of minimum affine dimension

`Langlands.Ngo.Support.affineDimensionOpen` proves
[`AffineDimensionOpenStatement`](AffineDimensionOpen.md).
Let $P\to S$ be a smooth commutative group scheme of relative dimension $d$.
Write $\delta(s)$ for the affine dimension of its neutral geometric fibre
at $s$, as in [`HasAffineDimensionAt`](../../AbelianScheme/AffineDimensionAt.md).

## Comparing the two descriptions of the affine dimension

The Chevalley rank locus allows any geometric point over $s$. By
`chevalleyRanksWellDefined` and `ChevalleyRankOpenness.mem_iff` we can
test membership using the ranks $(a,t)$ over
$\operatorname{Spec}\overline{\kappa(s)}$. Pull the relative identity
component witnessing $\delta(s)$ back to this geometric point.
`RelativeIdentityComponent.smoothBaseChange` identifies the pullback as
the identity component of the fibre, even if the fibre is disconnected.
`GeometricChevalley.on_component` gives a Chevalley quotient on this
component whose kernel has dimension $t$. Thus $t$ also witnesses the
affine dimension at $s$. Uniqueness in
[`affineDimensionAt`](../../AbelianScheme/AffineDimensionAtProof.md)
gives $t=\delta(s)$.

Consequently $V_n=\{s\mid\delta(s)\le n\}$ is the affine rank locus
with bound $n$, open by
[`chevalleyRankSemicontinuity`](../../AbelianScheme/ChevalleyRankSemicontinuityProof.md).
If $x$ specializes to $y$, the open set $V_{\delta(y)}$ contains $y$
and hence $x$. This proves $\delta(x)\le\delta(y)$. For a generic point
$x$ of $Z$, every point of $Z$ is a specialization of $x$, so
[`AffineDimensionSpecializes.minimum_iff`](DeltaRegularityProof.md)
gives $\delta(x)=\min_{s\in Z}\delta(s)$.

## Choosing the point after shrinking

Suppose $p:S\to\operatorname{Spec} K$ is locally of finite type over an
algebraically closed field $K$. For any open neighbourhood $U$ of $x$,
the locally closed set $Z\cap(U\cap V_{\delta(x)})$ contains $x$.
Since $S$ is Jacobson, `nonempty_inter_closedPoints` gives a point $y$
of this intersection closed in $S$. Membership in $V_{\delta(x)}$ gives
$\delta(y)\le\delta(x)$, and membership in $Z$ gives the reverse inequality.
The residue field at $y$ is a finite extension of $K$ and thus isomorphic
to $K$ over $K$. Mathlib's `pointOfClosedPoint` uses this isomorphism
to give a section $r$ of $p$. The lemmas `pointOfClosedPoint_comp` and
`pointOfClosedPoint_apply` give $p\circ r=\mathrm{id}$ and image $\{y\}$.

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Lemma 5.6.3
(p. 100), states semicontinuity for groups of finite type. The Lean rank
theorem used here only requires smoothness of the commutative group.
The minimum on a support occurs in §§7.1.5–6 (p. 112) and Proposition
7.2.2 (p. 114). The last step above makes explicit the choice of a point
after shrinking, as used over an algebraic closure of a finite field in
§§7.7.1–2 (p. 128). The source is `ngo-2010-fundamental-lemma-published`
(SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
