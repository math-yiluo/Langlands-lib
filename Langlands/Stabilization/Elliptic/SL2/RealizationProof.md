# The full elliptic centralizer in SL₂: proof

The theorem `realization` proves [`RealizationStatement`](Realization.md).
Let $F$ be a number field and $G=\mathrm{SL}_2$ over $F$, the group scheme
`group F`. The proof assembles results already in the Library about $G$
and about the quadratic norm-one torus in $G$.

## The group

`isQuasiSplit_group` takes the split pinning of $\mathrm{SL}_{1+1}$ given by
[`specialLinearSimplyConnectedPinning`](../../../GroupScheme/Reductive/SpecialLinearPinningProof.md)
for $n=1$. Its negative dynamic Borel is a field-defined geometric Borel,
so `SplitPinning.isQuasiSplit` in
[`PinnedGeometricBorel`](../../../GroupScheme/Reductive/PinnedGeometricBorel.md)
gives `IsQuasiSplit (group F)`. Simple connectedness is
[`SpecialLinear.isSimplyConnected`](../../../GroupScheme/SpecialLinearSimplyConnected.md)
for the index type `Fin 2`. Neither step uses that $F$ is a number field.

## A model for each nonsquare

Let $d\in F$ be a nonsquare and $E=F[\eta]/(\eta^2-d)$. The definition
`torusModel d` fills the fields of `TorusModel d` as follows.

* The inclusion is the norm-one embedding
  [`schemeEmbed d`](../../../Endoscopy/EllipticSL2/Scheme.md), which sends
  $a+b\eta$ to $\begin{pmatrix}a&b\\db&a\end{pmatrix}$.
  Its maximality is the third clause of
  [`scheme`](../../../Endoscopy/EllipticSL2/SchemeProof.md), which applies
  because a number field has characteristic zero.
* The cover field is `SpecialLinear.isSimplyConnectedDerivedCover_id` from
  [`SplitK2CoverRankOne`](../../../Covering/BrylinskiDeligne/SplitK2CoverRankOne.md).
  It shows that both identity maps of $G$ form a simply connected
  derived cover. $G$ is semisimple and perfect, hence its own derived
  subgroup. Every incoming central isogeny from a semisimple group is an
  isomorphism, which gives the universal property of the identity cover.
* The section of a norm-one unit $z$ is `rationalSection d z`, the image under
  `schemeEmbed d` of the rational point with quadratic coordinates $z$.
* The matrix field is `coordinates_extendSection_rationalSection`. Let
  $R$ be an $F$-algebra and $X=\operatorname{Spec}R$. Then
  `affinePointsEquiv_eq_map_pointsEquiv` writes the affine matrix
  coordinates of a point as its relative-test coordinates
  `SpecialLinear.pointsEquiv`, transported along the identification
  `Corepresented.affineSectionsAlgEquiv R` of $\Gamma(X,\mathcal O_X)$ with
  $R$. This is `Corepresented.map_affineSectionsIso_pointsEquiv` in
  [`CorepresentedAffineComparison`](../../../GroupScheme/CorepresentedAffineComparison.md).
  By `pointsEquiv_rationalSection` and `embed_map`, the relative-test
  coordinates of the pulled-back section are the image of the matrix
  `embed d z` under $F\to\Gamma(X,\mathcal O_X)$. The identification is an
  $F$-algebra isomorphism, so it commutes with the structure maps from $F$.
  Hence `map_pointsEquiv_rationalSection` gives the scalar extension of
  `embed d z` to $R$.
* For $z=a+b\eta$ with $b\ne0$ the centralizer field pairs
  `mono_schemeEmbed d` with the subgroup-functor equality
  `range_schemeEmbed d z`. That equality identifies the range of the
  embedding with `pointCentralizer` of the section on all tests over $F$.

## The preimage projection

Let `m : TorusModel d` be any model. In `m.choice` the derived inclusion
and the covering map are both identities of $G$. The preimage torus is
the pullback in group schemes of $\mathrm{id}_G\circ\mathrm{id}_G$ along
the maximal torus inclusion of `m`. A pullback of an isomorphism is an
isomorphism, so the second projection `subgroupIntersectionSnd` is an
isomorphism of group schemes. `Choice.scToTorus` is this projection in the
additive notation of commutative group schemes. `isIso_scToTorus` writes
the inverse projection in the same notation and checks both composites
there. Hence `IsIso m.choice.scToTorus` holds for every model, whatever
its inclusion, sections and cover proof.

The theorem `realization` depends only on the axioms `propext`,
`Classical.choice` and `Quot.sound`.
