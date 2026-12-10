# The canonical λ-adic pullback comparison is an isomorphism

`canonicalPullbackIsIso` proves `CanonicalPullbackIsIsoStatement` in universe `u`.
It identifies the component of `ambientPullbackMap` at a lisse reduction system
with a composite of isomorphisms. The proof of the ambient comparison
`isIso_ambientPullbackMap_app` applies to every tower of étale modules on the
target when both schemes are quasi-compact and quasi-separated.

## The comparison of integral limits

`preservesLimitsOfSize_integralUpperStar` uses
`AlgebraicGeometry.ProEtale.preservesLimitsOfSize_upperStar_ab` from the
weil-conjectures package. That theorem computes pro-étale pullback on
affine test objects with split affine covers. For an affine target, an
initial weakly étale factorization of the test object computes the
sections of the pullback by evaluation of the original sheaf. Limits
commute with evaluation, and restriction to affine target opens gives
the result for a quasi-compact, quasi-separated target. The construction
uses the ind-étale henselization and affine basis of Bhatt and Scholze,
*The pro-étale topology for schemes*, Definition 2.2.10, Theorem 2.3.4
and Lemma 4.2.4 (arXiv:1309.1198v2, pp. 11–12 and 28–29).
[Bhatt–Scholze](https://arxiv.org/pdf/1309.1198v2)

The forgetful functors from integral module objects to abelian sheaves
preserve and reflect limits. `ProEtale.CondensedRing.upperStarForgetIso`
identifies the underlying sheaf of the module pullback with the pullback
of the underlying sheaf. Thus pullback of integral module objects
preserves small limits. In particular, `limit.post` for the tower
`S ⋙ integralLevel P X` is an isomorphism.

## The derived comparison

After unfolding `ambientPullbackMap`, the proof uses the inverse component
of `derivedUpperStarExtendScalarsIso`, the image of the component of
`singleUpperStarIso`, the image of `limit.post`, and the image of the
limit of `integralLevelUpperStarIso`. The degree-zero and derived
scalar-extension functors carry the indicated isomorphisms to
isomorphisms. For the last factor the proof first takes the limit of the
levelwise isomorphism of towers.

The exact statement follows by applying the ambient result to `S.obj`.
The structural morphisms of the separated finite-type schemes to the
spectrum of the base field give quasi-compactness and quasi-separatedness.
The reduction-system convention comes from Deligne, *Rapport sur la formule
des traces*, SGA 4½, Definition 2.1 and §2.11 (printed pp. 82 and 85).
The pro-étale integral realization uses the setting of Bhatt–Scholze,
Lemma 6.8.2 and Proposition 6.8.4(1) (arXiv:1309.1198v2, pp. 58–59).
[Bhatt–Scholze, §6.8](https://arxiv.org/pdf/1309.1198v2#page=58)
