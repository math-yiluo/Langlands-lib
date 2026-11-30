# Models of finite diagrams of bounded constructible `ℓ`-adic complexes

The module `Langlands.Correspondence.Laumon.LadicFiniteDiagramModels` proves that a finite
diagram of bounded constructible `ℓ`-adic complexes on a scheme has models with smaller
coefficients. There are two steps:

1. **Rational descent.** On a noetherian scheme, a finite diagram of bounded constructible
   `ℚ̄_ℓ`-complexes comes from bounded constructible complexes over one finite extension `F` of
   `ℚ_ℓ` in `ℚ̄_ℓ`, with morphisms over `F`.
2. **Integral models.** On a topologically noetherian scheme, a finite diagram of bounded
   constructible `E`-complexes, for a finite subextension `E`, comes from bounded constructible
   `𝒪_E`-complexes. The morphisms are integral after multiplication by one power `ℓ^N`.

The module `Langlands.Correspondence.Laumon.NearbyCyclesIntegralModelProof` combines the two to
prove `NearbyCyclesIntegralModelStatement`.
[Proof of the integral model statement](NearbyCyclesIntegralModelProof.md)

All declarations are in the namespace `Langlands.Henniart.Laumon`.

## Notation

Let `X` be a scheme, `ℓ` a prime and `Ω = ℚ̄_ℓ` (`PadicAlgCl ℓ`). A finite subextension
`E ⊆ Ω` of `ℚ_ℓ` is an element of `PadicAlgCl.FiniteIntermediateField ℓ`, and `𝒪_E` is its ring
of integers. The complexes are objects of the derived categories of pro-étale module objects
over the condensed coefficient rings `Ω_X` (`padicAlgClRingObj X ℓ`), `E_X`
(`padicSubfieldRingObj X ℓ E`, also written `condensedRingObj (Profinite.continuousMapRingObj E.1) X`)
and `𝒪_{E,X}` (`condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) X`). Write

- `T_{E,Ω} = Ω ⊗ᴸ_E -` for weil-conjectures' `ProEtale.derivedExtendScalarsToPadicAlgCl X ℓ E`;
- `T_{E,F} = F ⊗ᴸ_E -` for `ProEtale.derivedExtendScalarsSubfield X ℓ h`, where `h : E ≤ F`;
- `τ_h : T_{E,F} ⋙ T_{F,Ω} ≅ T_{E,Ω}` for the transitivity isomorphism
  `ProEtale.derivedExtendScalarsCompIso X ℓ h`;
- `E ⊗ᴸ_{𝒪_E} -` for the derived extension of scalars along `𝒪_E → E`. On the bounded
  constructible subcategories it is `ProEtale.boundedConstructibleExtendScalars X ℓ E`; on the
  whole derived categories it is `L(Mod.extendScalars (coefficientMap
  (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))`.

"Bounded constructible" is weil-conjectures' `boundedConstructible`. A *finite diagram* is a
family of objects `K i` and a finite family of morphisms `g r : K (s r) ⟶ K (t r)`, with source
and target indices `s r` and `t r`. No relation among the morphisms is imposed.

## Rational models over one finite subextension

- `additive_derivedExtendScalarsToPadicAlgCl`: the instance that `T_{F,Ω}` is additive. It is
  found by `inferInstance`, because the functor is triangulated. It is declared so that it is
  also found in modules where the coefficient ring objects carry their monoid structures through
  other instance paths. One such module is
  `Langlands.Correspondence.Laumon.NearbyCycleCoefficients`, where they come from
  weil-conjectures' `ProEtale.ModuleObjectRingedComparison.coefficientMonoid`.
- `exists_padicSubfield_models`: on a noetherian scheme (`IsNoetherian X`), finitely many
  bounded constructible `Ω`-complexes `K i` descend to one finite subextension `F`. That is,
  there are bounded constructible `F`-complexes `A i` and isomorphisms `T_{F,Ω} A i ≅ K i`.
  Each `K i` descends to its own field `E i` by weil-conjectures'
  `ProEtale.exists_padicAlgCl_finite_descent`. That theorem also says the model stays a bounded
  constructible model after every finite enlargement of the field. Take `F` above all `E i`
  (Mathlib's `Finite.exists_le`) and `A i = T_{E i,F} A₀ i`.
- `exists_padicSubfield_map_of_iso`: one morphism descends after enlarging the field. Let
  `X` be topologically noetherian, `A`, `B` bounded constructible `F`-complexes,
  `e : T_{F,Ω} A ≅ K`, `e' : T_{F,Ω} B ≅ L` and `f : K ⟶ L`. Then there are `G ≥ F` and
  `g : T_{F,G} A ⟶ T_{F,G} B` such that `T_{G,Ω} g` is `f` up to the isomorphisms
  `τ_h ≪≫ e : T_{G,Ω} T_{F,G} A ≅ K` and `τ_h ≪≫ e'`. Weil-conjectures'
  `ProEtale.exists_derivedExtendScalarsToPadicAlgCl_map_eq` gives `G` and `g` with
  `T_{G,Ω} g = τ_h ≫ (e ≫ f ≫ e'⁻¹) ≫ τ_h⁻¹`. The claimed square follows by cancelling the
  isomorphisms (`simp`).
- `padicSubfield_map_comp_compIso_hom`: enlarging the field keeps a descended morphism. Suppose
  `T_{F,Ω} g ≫ e' = e ≫ f`, and let `F ≤ G`. Then `T_{G,Ω} (T_{F,G} g)` is `f` up to the same
  isomorphisms `τ_h ≪≫ e` and `τ_h ≪≫ e'`. This is the naturality of `τ_h`.
- `exists_padicSubfield_diagram_model`: on a noetherian scheme (`IsNoetherian X` and
  `TopologicalSpace.NoetherianSpace X`), a finite diagram of bounded constructible
  `Ω`-complexes, with objects indexed by a finite type and morphisms by `Fin m`, descends to
  one finite subextension `F`. There are bounded constructible `F`-complexes `A i`, isomorphisms
  `e i : T_{F,Ω} A i ≅ K i` and morphisms `g' r : A (s r) ⟶ A (t r)` with
  `T_{F,Ω} g' r ≫ e (t r) = e (s r) ≫ g r`.

  The proof is by induction on `m`. For `m = 0` the objects descend by
  `exists_padicSubfield_models`, and there are no morphisms (`Fin.elim0`). For `m + 1`, the
  induction hypothesis descends the morphisms `g r.succ` to `F`. Then
  `exists_padicSubfield_map_of_iso` descends `g 0` to some `G ≥ F`. The new data over `G` are
  the objects `T_{F,G} A i`, the isomorphisms `τ_h ≪≫ e i` and the morphisms given by
  `Fin.cases`: the new morphism for `0`, and `T_{F,G} g' r` for `r.succ`. These objects are
  bounded constructible by weil-conjectures'
  `ProEtale.boundedConstructible_derivedExtendScalarsSubfield_obj`. The squares hold by the
  previous two theorems. Only the naturality of `τ_h` is used. No compatibility of the
  transitivity isomorphisms for three fields is needed.

## Integral models over a fixed finite subextension

- `exists_boundedConstructible_integral_diagram_model`: let `X` be topologically noetherian and
  `E` a finite subextension. A finite diagram in the bounded constructible `E`-complexes, with
  morphisms indexed by a finite type, has a model over `𝒪_E` up to one power of `ℓ`. There are
  bounded constructible `𝒪_E`-complexes `K₀ i`, isomorphisms `e i : E ⊗ᴸ_{𝒪_E} K₀ i ≅ A i`,
  morphisms `g₀ r : K₀ (s r) ⟶ K₀ (t r)` and one `N` with
  `(E ⊗ᴸ g₀ r) ≫ e (t r) = e (s r) ≫ ℓ^N • g r`. Everything is stated in the bounded
  constructible subcategories.

  The integral models `K₀ i` and the `e i` come from weil-conjectures'
  `ProEtale.exists_boundedConstructibleExtendScalars_obj_iso`. For each `r`, weil-conjectures'
  `ProEtale.exists_pow_smul_eq_boundedConstructibleExtendScalars_map`, applied to
  `e (s r) ≫ g r ≫ e (t r)⁻¹`, gives `M r` and `θ r` with
  `E ⊗ᴸ θ r = ℓ^{M r} • (e (s r) ≫ g r ≫ e (t r)⁻¹)`. Let `N` be an upper bound of the
  finitely many `M r` and `g₀ r = ℓ^{N − M r} • θ r`. The square then follows from the
  additivity of `E ⊗ᴸ_{𝒪_E} -` (`Functor.map_zsmul`), `ℓ^{N − M r} ℓ^{M r} = ℓ^N` and the
  linearity of composition.
- `exists_integral_diagram_model`: the same result for complexes in the whole derived
  categories, assumed and concluded bounded constructible, with the functor
  `L(Mod.extendScalars (coefficientMap (padicIntegersRingObjToContinuousMapRingObj ℓ E) X))`.
  This is the form `NearbyCyclesIntegralModelStatement` uses. It follows from the previous theorem
  by applying the inclusion functor `(boundedConstructible _).ι`. The derived extension of
  scalars `ProEtale.boundedConstructibleExtendScalars X ℓ E` of the subcategories is the
  restriction of this functor, by definition.

## Axioms and sources

`#print axioms Langlands.Henniart.Laumon.nearbyCyclesIntegralModel`, which uses
`exists_padicSubfield_diagram_model` and `exists_integral_diagram_model`, reports `propext`,
`Classical.choice` and `Quot.sound`. The module imports `Langlands.MathlibBase` and the
weil-conjectures modules (commit `a25955cde4f85f67bef3149a6efc3efe20c22132`)
`WeilConjectures.AlgebraicGeometry.PadicAlgClFiniteDescent`,
`WeilConjectures.CategoryTheory.ModuleObjects.EllAdicIntegralModel` and
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.TwoColimitHomSurj`.

- For `ProEtale.exists_padicAlgCl_finite_descent`, weil-conjectures cites Hemo–Richarz–Scholbach,
  *Constructible sheaves on schemes*, Lemma 7.9 and Theorem 7.7.
- `ProEtale.exists_boundedConstructibleExtendScalars_obj_iso` and
  `ProEtale.exists_pow_smul_eq_boundedConstructibleExtendScalars_map` are consequences of the
  localization theorem `ProEtale.isLocalization_boundedConstructibleExtendScalars` of
  weil-conjectures. Its inputs are the integral models
  `ProEtale.CondensedRing.continuousConstructible_integral_model` and the clearing of
  denominators `ProEtale.CondensedRing.continuousConstructible_clear_denominators`. For these
  weil-conjectures cites Bhatt–Scholze, *The pro-étale topology for schemes*: Lemma 6.8.13 and
  Proposition 6.8.14(2) for the integral models, Lemma 6.8.12 and Proposition 6.8.14(2) for the
  clearing of denominators.
