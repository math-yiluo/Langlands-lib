# Stalk dimensions under a finite extension of the base field

Let `k` be a finite field, `ℓ ≠ char k` a prime, `X` a scheme over `k` (an object of
`Over (Spec k)`, locally of finite type, quasi-compact and separated) and `L` a bounded
constructible complex on `X` with coefficients `Λ = Profinite.padicAlgClRingObj ℓ`. The module
`EulerPoincare` defines the stalk dimension `stalkDimension k ℓ X L i z = dim_E (𝓗ⁱL)_z̄` at a
closed point `z` through the Weil realization: it is the dimension over `E = PadicAlgCl ℓ` of the
stalk at `z` of the `i`-th cohomology sheaf of the Weil complex `weilRealization k ℓ X L`.
The signed stalk rank is `stalkRank k ℓ X L z = Σ_i (−1)ⁱ dim (𝓗ⁱL)_z̄`.

This module proves that these numbers do not change under pullback along a morphism lying over a
finite extension `k ⊂ k₁` of the base field:

**`stalkDimension_schemeUpperStar`.** Let `k₁` be a finite field with `Algebra k k₁` and
`ℓ ≠ char k₁`, let `X₁` be a scheme over `k₁` with the same finiteness hypotheses, and let
`g : X₁ ⟶ X` be a morphism of schemes with `g ≫ (X → Spec k) = (X₁ → Spec k₁) ≫ (Spec k₁ → Spec k)`.
For every `i`, every closed point `z₁` of `X₁` and every closed point `z` of `X` with
`g(z₁) = z`,

`stalkDimension k₁ ℓ X₁ (g^*L) i z₁ = stalkDimension k ℓ X L i z`,

where `g^*L = (schemeUpperStar ℓ g).obj L`. Consequently (`stalkRank_schemeUpperStar`)
`stalkRank k₁ ℓ X₁ (g^*L) z₁ = stalkRank k ℓ X L z`. The typical case is the projection
`X₁ = X ⊗_k k₁ → X`, for instance the base change map `fourierLineBaseChange k k₁` of the affine
line. The statement is the familiar fact that the geometric stalks of `g^*L` at `z̄₁` are those
of `L` at the geometric point `g(z̄₁)` over `z`, and that the stalk of a sheaf at a closed point
does not depend on the geometric point chosen over it.

## Geometric stalks

`geometricStalkDimension H t` is the dimension of `Γ(Spec Ω, t^*H)` for an `ℓ`-adic sheaf `H`
on `X` and a point `t : Spec Ω ⟶ X` with values in a field `Ω`.
`geometricStalkDimension_iso_comp` says that reparametrizing `t` by an isomorphism
`Spec Ω' ≅ Spec Ω` does not change it (weil-conjectures' `ProEtale.upperStarComp` and
`ProEtale.globalSectionsUpperStarIso`).

`stalkLinearEquivOfIso` turns an isomorphism of Weil sheaves into linear isomorphisms of their
stalks at closed points.

`finrank_stalk_eq_finrank_stalkObj`: the stalk `F_z` of a Weil sheaf `F` at a closed point `z`
(weil-conjectures' `WeilSheaf.stalk`, taken at the geometric point
`geometricFiberPointOfFinitePoint z` of the geometric fibre `X_k̄`) has the dimension of
`F.stalkObj s` for any geometric point `s : Spec k̄ ⟶ X_k̄` over `z`. By weil-conjectures'
`exists_iso_comp_eq_comp_geometricGaloisFrobenius_pow`, two such geometric points differ by an
automorphism of `Spec k̄` and a power of the geometric Frobenius of `X_k̄`. The Weil structure
of `F` identifies the stalks along the Frobenius power (`WeilSheaf.stalkObjFrobeniusPowIso`), and
the automorphism is a reparametrization.

`finrank_stalk_upperStar`: for a morphism `φ : Y ⟶ X` over `k`, a closed point `y` of `Y` and
`x = φ(y)`, the stalk of the Weil sheaf `φ^*F` at `y` has the dimension of `F_x`. The stalk of
`φ^*F` at the geometric point `s_y` over `y` is the stalk of `F` at `s_y ≫ φ_k̄`
(weil-conjectures' `WeilSheaf.isIso_stalkObjHomOfUpperStar`, with `φ_k̄` the induced map of
geometric fibres), and `s_y ≫ φ_k̄` lies over `x`, so the previous result applies on both sides.
The proof sets `backward.isDefEq.respectTransparency false` locally, so that the instance
`IsIso (𝟙 _)` is found for the identity comparison map.

## The stalk dimension as a geometric stalk

`homologySheafWeilRealizationIso`: the `i`-th cohomology sheaf of the Weil realization of `L` is
the pullback to the geometric fibre `X_k̄`, with its canonical Weil structure
(`ProEtaleWeilSheaf.geometricFiberPullback`), of the `i`-th cohomology sheaf
`curveCohomologySheaf ℓ X L i` of `L`. The isomorphism is obtained in the condensed model of Weil
sheaves, where `ProEtaleWeilSheaf.toCondensed` is fully faithful (`preimageIso`). It is the
composite of weil-conjectures' isomorphisms

- `homologyFunctorCompToCondensedIso` (cohomology sheaves of Weil complexes in the condensed
  model),
- `WeilComplex.finiteBaseNativeDescentComparison` (the Weil realization as descent to the
  geometric fibre),
- `mapDerivedCategoryHomologyFunctorIso` for the exact functor `geometricFiberWeilLowerStar`
  (descent commutes with cohomology sheaves),
- the counit of `adicSheafEquivCondensedMod` (an `ℓ`-adic sheaf is the condensed module it
  defines), and
- `geometricFiberPullbackCompToCondensedIso` (the geometric fibre pullback in the condensed
  model).

`stalkDimension_eq_geometricStalkDimension`: for every geometric point `s` of `X_k̄` over the
closed point `z`, `stalkDimension k ℓ X L i z` is
`geometricStalkDimension (curveCohomologySheaf ℓ X L i) (s ≫ X_k̄ → X)`. This is
`finrank_stalk_eq_finrank_stalkObj` followed by `homologySheafWeilRealizationIso` and
`ProEtale.upperStarComp`.

`stalkDimension_congr` and `stalkRank_congr`: isomorphic complexes have the same stalk
dimensions and signed stalk ranks.

## Change of base field

`restrictBase k k₁ V` regards a scheme `V` over `k₁` as a scheme over `k`, through
`Spec k₁ ⟶ Spec k`. It keeps the hypotheses locally of finite type (since `k₁` is finite over `k`),
quasi-compact and separated (instances below the definition).

`stalkDimension_restrictBase`: `stalkDimension k ℓ (restrictBase k k₁ V) L i v` equals
`stalkDimension k₁ ℓ V L i v`. Both sides are geometric stalk dimensions of the same sheaf
`curveCohomologySheaf ℓ V L i` by `stalkDimension_eq_geometricStalkDimension`. Over `k₁` the
point is `t' = s' ≫ (V_{k̄₁} → V)` for the geometric point `s'` of `V_{k̄₁}` over `v`. Over `k`
the point is `φ ≫ t'`, where `φ : Spec k̄ ≅ Spec k̄₁` comes from the `k`-isomorphism
`algebraicClosureAlgEquiv k k₁ : k̄₁ ≃ k̄` of weil-conjectures. The square
`(φ ≫ t') ≫ (V → Spec k) = Spec k̄ → Spec k` holds because that isomorphism is a `k`-algebra map,
so `φ ≫ t'` lifts to a geometric point of the fibre of `V` over `k` that lies over `v`. The two
dimensions agree by `geometricStalkDimension_iso_comp`.

## Pullback

`stalkDimension_upperStar`: for a morphism `f : Y ⟶ X` of schemes over `k`, a closed point `y` of
`Y` and `x = f(y)`,
`stalkDimension k ℓ Y (f^*L) i y = stalkDimension k ℓ X L i x`, where `f^*` is
`boundedConstructibleUpperStar`. The Weil realization commutes with pullback
(`weilRealizationUpperStarIso` of the module `WeilRealizationOperations`), pullback of Weil
complexes commutes with cohomology sheaves (weil-conjectures'
`WeilComplex.homologySheafUpperStarIso`), and `finrank_stalk_upperStar` compares the stalks.

`stalkDimension_schemeUpperStar` is `stalkDimension_restrictBase` for `X₁`, followed by
`stalkDimension_upperStar` for the morphism `Over.homMk g hg : restrictBase k k₁ X₁ ⟶ X` of
schemes over `k`. `stalkRank_schemeUpperStar` sums these equalities.

## Remarks

Every declaration of this module depends only on `propext`, `Classical.choice` and `Quot.sound`.
This was checked with `#print axioms` in the pinned environment.

The module removes two global weil-conjectures instances with `attribute [-instance]`, as the
module `FourierRealization` does: `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`. With them removed, the instances
found are the ones the imported operations are stated with.

The finite extension `k₁` is not assumed to be the residue field of `z`, and nothing requires
`z₁` to be a rational point: the equality holds at every closed point `z₁` over `z`.
