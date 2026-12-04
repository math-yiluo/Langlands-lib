# Functoriality of pullback maps on right derived functors along exact functors

All declarations are in the namespace `Langlands.Cohomology.ExactBaseChange`.

A morphism of spaces gives an exact inverse image functor on sheaves and a map
from global sections on the target to global sections of the inverse image on the
source. Deriving that map gives the pullback maps on cohomology. This module
defines these maps in the abstract setting of an exact functor, computes them
on arbitrary right resolutions, and proves that they are compatible with
identities and composites and with natural transformations between exact
functors. These laws are what is needed to assemble pullback maps along the
levels of a tower into a diagram.

## Setting

- `C₁`, `C₂`, `C₃` are abelian categories with injective resolutions
  (`HasInjectiveResolutions`), with objects in universes `u₁`, `u₂`, `u₃` and
  morphisms in `v₁`, `v₂`, `v₃`. `D` is an abelian category.
- `F₁ : C₁ ⥤ D`, `F₂ : C₂ ⥤ D` and `F₃ : C₃ ⥤ D` are additive functors.
- `α : C₁ ⥤ C₂` (and `α'`, and `β : C₂ ⥤ C₃`) are additive functors that
  preserve finite limits and homology. These are the hypotheses of
  `compComparisonNatTrans` in `ExactBaseChange`.

## Preliminaries

`preservesHomology_comp α β`: a composite of additive functors of abelian
categories that preserve homology preserves homology. Each factor preserves
finite limits and finite colimits by Mathlib's
`preservesFiniteLimits_of_preservesHomology` and
`preservesFiniteColimits_of_preservesHomology`, hence so does the composite, and
Mathlib's instance `preservesHomologyOfExact` applies. This supplies the
instance `[(α ⋙ β).PreservesHomology]` assumed by `exactPullbackNatTrans_comp`.

`resolutionComparison_rightDerived_app σ ε n`: for a natural transformation
`σ : G ⟶ G'` of additive functors `C ⥤ D` and a right resolution
`ε : A[0] ⟶ K` (a quasi-isomorphism), `resolutionComparison G ε n` followed by
the component at `A` of `NatTrans.rightDerived σ n` equals the homology map of
`σ` on `K` followed by `resolutionComparison G' ε n`. The proof uses Mathlib's
`InjectiveResolution.rightDerived_app_eq` and naturality of
`NatTrans.mapHomologicalComplex`. The same argument appears in
`resolutionComparison_rightDerived` of `ExactBaseChange.ResolutionProof` with a
composite `F₁ ⋙ β` as source.

`resolutionComparison_injectiveResolution G A n`: for Mathlib's chosen injective
resolution `I` of `A`, `resolutionComparison G I.ι n` is the inverse of
`I.isoRightDerivedObj G n`, by `resolutionComparison_eq` with the identity
lift. The functoriality proofs below cancel this map on the left. That it is an
isomorphism is the published lemma `isIso_resolutionComparison_injectiveResolution`
of `ExactBaseChange.Paste`, which the proofs call as
`isIso_resolutionComparison_injectiveResolution (F₁ := F₁) A n`.

## The pullback transformation

For `τ : F₁ ⟶ α ⋙ F₂`,

`exactPullbackNatTrans τ n : F₁.rightDerived n ⟶ α ⋙ F₂.rightDerived n`

is `NatTrans.rightDerived τ n` followed by `compComparisonNatTrans α F₂ n`, the
comparison `Rⁿ(α ⋙ F₂) ⟶ α ⋙ Rⁿ F₂` of `ExactBaseChange`, defined because `α`
of an injective resolution of `A` is a resolution of `α A`. When `F₁` and `F₂`
are global sections functors, `α` is an exact inverse image and `τ` is
restriction of sections, its component at a sheaf is the pullback map
`Hⁿ(Y, F) ⟶ Hⁿ(X, α F)`.

For complexes `K` over `C₁` and `K'` over `C₂` and a cochain map
`ψ : α K ⟶ K'`, `pullbackComplexMap τ ψ : F₁ K ⟶ F₂ K'` is `τ` on `K`, then the
identification of `(α ⋙ F₂) K` with `F₂ (α K)`
(`Functor.mapHomologicalComplexCompIso` of the identity isomorphism), then
`F₂ ψ`. Its component in degree `q` is `τ.app (K.X q) ≫ F₂.map (ψ.f q)`
(`pullbackComplexMap_f`).

`resolutionComparison_exactPullbackNatTrans τ ε ε' ψ hψ n` computes the pullback
with right resolutions. Let `ε : A[0] ⟶ K` be a right resolution of `A`, let
`ε' : (α A)[0] ⟶ K'` be a right resolution of `α A`, and let `ψ` satisfy
`hψ : mapResolutionAugmentation α ε ≫ ψ = ε'`. Then
`resolutionComparison F₁ ε n` followed by the component at `A` of
`exactPullbackNatTrans τ n` equals the homology map of `pullbackComplexMap τ ψ`
followed by `resolutionComparison F₂ ε' n`. The proof combines
`resolutionComparison_rightDerived_app`, the published
`resolutionComparison_compComparison` (the composite comparison computed on the
resolution `ε`, whose image under `α` is a resolution by
`quasiIso_mapResolutionAugmentation`) and
`resolutionComparison_mapResolutionAugmentation`.

## Functoriality

`exactPullbackNatTrans_id n`: along the identity functor of `C₁`, the pullback of
the identity transformation `(Functor.leftUnitor F₁).inv` is
`(Functor.leftUnitor (F₁.rightDerived n)).inv`, whose components are
identities. The instance `[(𝟭 C₁).PreservesHomology]` is a hypothesis. After the
isomorphism `resolutionComparison F₁ I.ι n`, the resolution formula with
`ε = ε' = I.ι` and `ψ` the identification of `𝟭` on complexes
(`Functor.mapHomologicalComplexIdIso`) reduces the claim to
`pullbackComplexMap = 𝟙`, which holds degreewise.

`exactPullbackNatTrans_comp τ₁ τ₂ n`: for `τ₁ : F₁ ⟶ α ⋙ F₂` and
`τ₂ : F₂ ⟶ β ⋙ F₃`, the pullback along `α ⋙ β` of `τ₁ ≫ α ◁ τ₂` equals
`exactPullbackNatTrans τ₁ n` followed by `α ◁ exactPullbackNatTrans τ₂ n`. The
instance `[(α ⋙ β).PreservesHomology]` is a hypothesis (see
`preservesHomology_comp`). After `resolutionComparison F₁ I.ι n`, both sides are
computed by the resolution formula on the resolutions `α I` of `α A` and
`β (α I)` of `β (α A)`. The left side uses `ψ` the identification of
`(α ⋙ β) I` with `β (α I)`, the right side uses identity maps twice. The two
cochain maps `F₁ I ⟶ F₃ (β (α I))` agree degreewise.

`exactPullbackNatTrans_comp_whiskerRight τ θ n`: for a natural transformation
`θ : α ⟶ α'` of exact functors, the pullback of `τ ≫ θ ▷ F₂` along `α'` equals
`exactPullbackNatTrans τ n` followed by `θ ▷ F₂.rightDerived n`. The map
`θ` on `I` is a map of resolutions from `α I` to `α' I` over `θ.app A`
(naturality of `θ` in degree zero), so `resolutionComparison_naturality` moves
`(F₂.rightDerived n).map (θ.app A)` past the comparison map, and the cochain
maps again agree degreewise. With an isomorphism `θ`, this transports a pullback
along `α` to one along an isomorphic functor `α'`, for example a composite of two
inverse images.

## Provenance

The construction is the standard derived-functor pullback, and the laws are its
standard functoriality. Both rest on the comparison of a right resolution with
an injective resolution in Cartan–Eilenberg, *Homological Algebra* (1956),
Chapter V, §3, printed p. 83 (PDF page 105). There, for an acyclic right complex
`X` over `A`, a map from `X` to the injective resolution over the identity of
`A`, unique up to homotopy by Proposition 1.1a, induces a natural homomorphism
`H(T(X)) → RT(A)` that does not depend on the choice of the map. In the Library
this is `resolutionComparison` with `resolutionComparison_eq` and
`resolutionComparison_naturality`. Literature ID
`provided-4e029ea5216cb6ce6bfc05060277910b86f223b69bc92c508711e3760612bd4e`.

Every functoriality proof here cancels the isomorphism
`resolutionComparison F₁ I.ι n` and compares cochain maps on explicit
resolutions. This reduces each law to the independence of the comparison from
the choice of lift.

The module is internal homological algebra for pullback maps on the cohomology
of sheaves with group action. Berkovich, *Étale equivariant sheaves on p-adic
analytic spaces* (unfinished manuscript, 1996), §1.2, pp. 3–5, defines the
inverse image of a sheaf along a morphism of spaces with operators and the
cohomology groups \(H^q(X\{G\}, F)\). The maps from the cohomology of a sheaf
to the cohomology of its inverse image are of the form `exactPullbackNatTrans`,
with `α` the inverse image and `τ` restriction of global sections. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
