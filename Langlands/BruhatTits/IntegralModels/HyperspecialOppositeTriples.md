# Integral opposite-root triples in a model with reductive special fibre

This module works with relative-component model data `D : RelativeComponentModelData R K G`
(module `Langlands.BruhatTits.IntegralModels.RelativeComponent`) and integral tori
`T : IntegralTorusData D S i` (module `Langlands.BruhatTits.IntegralModels.IntegralTorus`). Such a
`T` is a commutative group `T.torus` over `R`, an identification `T.genericIso` of its generic
fibre with `S`, and a homomorphism `T.inclusion : T.torus → D.neutral.group` whose generic
fibre is `i : S → G`. `T.IsClosedSplit` says that `T.torus` is a split torus and `T.inclusion`
is a closed subgroup.

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]`. For a maximal split torus
`iS` of a connected reductive `G/F`, a closed split integral torus over `iS`, and a neutral
special fibre that is connected reductive, the module shows that every relative root `a` has a
nonidentity integral point `g` in its root group. It also gives an opposite factor pair
`(g', g'')` in the root group of `-a` whose factors are integral too. By definition of
`RelativeRoot.IsOppositeFactorPair`, `g' * g * g''` then normalizes `iS`. This is the integral
form of the rank-one construction of representatives of relative reflections (Borel–Tits,
*Groupes réductifs*): for a model with connected reductive special fibre these representatives
can be chosen integral.

## `IntegralTorusData.exists_integral_rootPoint_reduction_ne_one`

Let `R` be a Henselian local domain with fraction field `K`, let `G/K` be affine, and let `D` be
relative-component model data. For an integral torus `T : IntegralTorusData D S i` with `T.torus`
split, and a relative root `a ∈ relativeRoots i`, there is an integral section `x` of the
neutral model such that `D.neutral.integralPointMap x ∈ rootGroupPoints i a` and
`D.neutral.reduction x ≠ 1`.

*Proof as implemented.* Let `χ` be the character of `T.torus` with generic character `a`, by
`T.genericCharacterEquiv`. Then `χ ≠ 0`, and by `T.mem_relativeRoots_specialCharacter_iff` its
special character is a relative root of the special-fibre torus. `IntegralModel.SplitRoot`
supplies a smooth integral model `M` of the root group of `χ`, with a map `j` of models into
`D.neutral`. By `IntegralModel.SplitRoot.integral_properties` and
`RelativeRoot.subgroup_baseChange`, the special fibre of `j` represents the root subgroup of the
special character. `RelativeRoot.exists_rootPoint_actual` gives a nonidentity residue-field point
`v` of that root subgroup. So `v` comes from a residue point `w` of `M`.
`IntegralModel.reduction_surjective` (smooth Henselian lifting) lifts `w` to an integral section
`z` of `M`. Take `x` to be the image of `z` under `j`. By naturality of `integralPointMap` and
`IntegralModel.SplitRoot.isRepresentedBy_genericHom` (with `T.generic_rootFunctor_eq`), its
generic point lies in the root group of `a`. By naturality of reduction, the reduction of `x` is
`v ≠ 1`.

## `exists_integralTorusData_of_relativeTorus`

Let `G/F` be a group, let `iS : S → G` be a split subtorus (`IsSplitSubtorus iS`), and let
`D : RelativeComponentModelData 𝒪[F] F G`. Let `𝒯/𝒪[F]` be a relative torus
(`RelativeTorus.IsTorus 𝒯.toGrp`) with a closed subgroup `j : 𝒯 → D.neutral.group`. Suppose that
`iS` factors as `f ≫ D.neutral.genericTorusMap 𝒯 j` through the generic fibre of `j`. Then there
is `T : IntegralTorusData D S iS` with `T.IsClosedSplit`.

*Proof as implemented.* Let `F^ur` be the inertia fixed field `inertiaFixedField F` of the
separable closure, with integers `fixedFieldIntegers F`; this ring is Henselian with
algebraically closed residue field. So `𝒯 ⊗ fixedFieldIntegers F` is a split torus, by
`RelativeTorus.IsTorus.isSplitTorus_of_henselian`. View `𝒯` as an integral model of its own
generic fibre, mapping to `D.neutral` by `j`. Then
`IntegralModel.characterValuationKernel_le_integralPoints_of_isSplitTorus`, base changed to
`fixedFieldIntegers F`, shows that the points of `S(F^ur)` with all characters of valuation zero
land in the integral points of `D.neutral ⊗ fixedFieldIntegers F`. Here one uses
`map_characterValuationKernel_le` for `f` and `hf`. Units of `fixedFieldIntegers F` have
valuation one, and `fixedFieldIntegers F ∩ F = 𝒪[F]`
(`IntegralModel.unramifiedIntegerRange_intersection`).
`IntegralModel.SplitTorusClosure.exists_isSplitTorus_genericTorusMap_eq_of_baseChange` then
extends `iS` to a closed split torus of `D.neutral`. Its output, with the group isomorphism
induced by the given isomorphism of commutative groups, is the required `IntegralTorusData`.

## `exists_integral_oppositeTriple_of_integralTorus`

Let `G/F` be connected reductive with `IsAffineHom G.X.hom`, and let `iS` be a maximal split
torus. Let `D : RelativeComponentModelData 𝒪[F] F G` have connected reductive neutral special
fibre, and let `T : IntegralTorusData D S iS` satisfy `T.IsClosedSplit`. For every
`a ∈ relativeRoots iS` there are `g ∈ rootGroupPoints iS a` with `g ≠ 1` and
`g ∈ D.neutral.integralPoints`, and a pair `p` with `RelativeRoot.IsOppositeFactorPair iS a g p`,
`p.1 ∈ D.neutral.integralPoints` and `p.2 ∈ D.neutral.integralPoints`.

*Proof as implemented.* `IntegralTorusData.exists_integral_rootPoint_reduction_ne_one` gives an
integral section `x` with generic point `g` in the root group of `a` and nonidentity reduction.
Since `integralPointMap` is injective, `g ≠ 1`. The point `g` is not positive for the identity
quotient `SpecialFibreQuotientData.identityQuotient D`: by
`SpecialFibreQuotientData.mem_identityQuotient_positivePoints`, positive points are the images of
integral sections with trivial reduction. The rank-one factorization `rootRankOneFactorization`
(module `Langlands.GroupScheme.Rational.RootRankOneFactorizationProof`) gives an opposite factor
pair `p` for `g`. The identity quotient is a reductive quotient because the special fibre is
connected reductive (`SpecialFibreQuotientData.identityQuotient_isReductiveQuotient`). So
`integralOppositeFactors` (module
`Langlands.BruhatTits.IntegralModels.IntegralOppositeFactorsProof`) says that both factors are
integral exactly when the quotient reduction of `g` is not the identity, which holds.

## Provenance

This module adds no definitions apart from private instances and a private group isomorphism
used in the proofs. The mathematics is the integral form, for models with connected reductive
special fibre as in Bruhat–Tits, *Groupes réductifs sur un corps local II*, of the rank-one
representatives of relative reflections of Borel–Tits, *Groupes réductifs*. The Lean proofs are
assembled from the Library results named above.
