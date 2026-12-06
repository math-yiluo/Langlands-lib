# The lax monoidal structure of derived restriction of scalars

## Generic results

Let `adj : F ⊣ G` be an adjunction between monoidal categories with `F` oplax
monoidal.

* `rightAdjointLaxMonoidal_μ_eq_projectionMorphism adj A A'`: with `G` lax
  monoidal by doctrinal adjunction (Mathlib's `Adjunction.rightAdjointLaxMonoidal`),
  `μ_G(A, A') = π(A, G A') ≫ G(A ◁ ε_{A'})`. Here
  `π = adj.projectionMorphism : G A ⊗ B ⟶ G(A ⊗ F B)` is the projection
  morphism (module `WeilConjectures.CategoryTheory.Adjunction.KunnethMap`), and
  `ε` is the counit.
* `μ_eq_projectionMorphism adj A A'`: the same formula for any lax monoidal
  structure on `G` that makes `adj` monoidal (`Adjunction.IsMonoidal`).

Section `GenericQh`. Let `adj : F ⊣ Rr` (with `F : DR ⥤ DS`) and
`adjh : Eh ⊣ Gh` (with `Eh : HR ⥤ HS`) be adjunctions between monoidal
categories with oplax monoidal left adjoints. Let `Qs : HS ⥤ DS` and
`Qr : HR ⥤ DR` be lax monoidal functors, `γ : Qs ⋙ Rr ≅ Gh ⋙ Qr` an
isomorphism and `c : Qr ⋙ F ⟶ Eh ⋙ Qs` a natural transformation.

* `rightAdjointLaxMonoidal_μ_obj_comp_of_projectionMorphism`: assume
  `hε`, that the counits correspond,
  `F(γ⁻¹_M) ≫ ε_{Qs M} = c(Gh M) ≫ Qs(εh_M)`. Assume also `hP`, that the
  projection morphisms correspond,
  `(γ⁻¹_Z ▷ Qr P) ≫ π(Qs Z, Qr P) ≫ Rr(Qs Z ◁ c P ≫ μ_Qs(Z, Eh P)) ≫ γ(Z ⊗ Eh P) = μ_Qr(Gh Z, P) ≫ Qr(πh(Z, P))`.
  Then, with `Rr` lax monoidal by doctrinal adjunction,
  `μ_Rr(Qs Z, Qs Z') ≫ Rr(μ_Qs(Z, Z')) ≫ γ(Z ⊗ Z') = (γ_Z ⊗ γ_{Z'}) ≫ μ_Qr(Gh Z, Gh Z') ≫ Qr(πh(Z, Gh Z') ≫ Gh(Z ◁ εh_{Z'}))`.

## Derived restriction of scalars

Let `C` be a Grothendieck abelian closed symmetric monoidal category whose
tensor product is additive in each variable, with functorial flat resolutions.
Let `φ : R ⟶ S` be a morphism of commutative monoid objects in `C`. The functor
`comap φ : Mod C S ⥤ Mod C R` is restriction of scalars and
`extendScalars φ` is extension of scalars (modules of
`WeilConjectures.CategoryTheory.ModuleObjects`).

* `derivedComapLaxMonoidal φ` (definition): the lax monoidal structure on
  `D(comap φ) = (comap φ).mapDerivedCategory`. It is
  `Adjunction.rightAdjointLaxMonoidal` of the derived adjunction
  `Mod.derivedExtendMapDerivedCategoryAdjunction φ : L(extendScalars φ) ⊣ D(comap φ)`,
  with the monoidal structure `leftDerivedFunctorMonoidal` on the left derived
  functor of extension of scalars.
* `derivedComapLaxMonoidal_μ_Qh φ Z Z'`: on images of objects `Z`, `Z'` of the
  homotopy category `K(Mod C S)`, the tensorator of `derivedComapLaxMonoidal φ`
  corresponds, through the comparison `(comap φ).mapDerivedCategoryFactorsh`,
  to `Qh` applied to the projection morphism of the adjunction induced on
  homotopy categories followed by `Gh(Z ◁ εh_{Z'})`. Here `Gh` is restriction of
  scalars on homotopy categories and `εh` is the counit of the induced
  adjunction. The identity has the form of the conclusion of the generic lemma
  above.
* `mapHomologicalComplex_projectionMorphism_comp_counit φ K P`: on cochain
  complexes `K`, `P` of `S`-modules, the projection morphism of the adjunction
  induced by `extendRestrictAdjunction φ` on complexes, followed by restriction
  of `K ◁ ε^ch_P`, is
  `Functor.LaxComplex.chainTensor (comap φ) K P`. That is the canonical lax
  tensorator of restriction of scalars on complexes, given in bidegree `(p, q)`
  by the tensorator `μ_comap(K^p, P^q)` of `Mod.comapLaxMonoidal φ`.
* `derivedComapLaxMonoidal_μ_Q φ K P`: with `γ = (comap φ).mapDerivedCategoryFactors`
  and the lax monoidal structure `Functor.LaxComplex.mapCochainComplexLax (comap φ)`
  on restriction of scalars on complexes,
  `μ(Q K, Q P) ≫ D(comap φ)(μ_Q(K, P)) ≫ γ(K ⊗ P) = (γ_K ⊗ γ_P) ≫ μ_Q(comap K, comap P) ≫ Q(chainTensor (comap φ) K P)`.
  This holds for all complexes `K`, `P`; no K-flatness is needed.

## Proof

`rightAdjointLaxMonoidal_μ_eq_projectionMorphism` and `μ_eq_projectionMorphism`
unfold the tensorator (`Adjunction.rightAdjointLaxMonoidal_μ`, respectively
`Adjunction.IsMonoidal.leftAdjoint_μ`) and the projection morphism, and use
naturality of the transpose. Writing `ε_A ⊗ ε_{A'}` as
`(ε_A ▷ F G A') ≫ (A ◁ ε_{A'})` gives the formula.

The generic lemma of section `GenericQh` is a chain of equalities. The first
step writes `μ_Rr` by the formula above. The second uses naturality of `π` in
its second variable (`Adjunction.projectionMorphism_natural_right`) along
`γ⁻¹_{Z'}`. Then come `hε`, naturality of `μ_Qs` in its second variable,
naturality of `γ` along `Z ◁ εh_{Z'}`, and `hP` at `(Z, Gh Z')`. The last
step writes `γ_Z ⊗ γ_{Z'}` as `(Rr Qs Z ◁ γ_{Z'}) ≫ (γ_Z ▷ Qr Gh Z')`.

`derivedComapLaxMonoidal_μ_Qh` applies the generic lemma with `Qs`, `Qr` the
functors `Qh` from homotopy categories to derived categories, `c` the counit
`leftDerivedFunctorCounit` of the left derived functor of extension of scalars,
`hε = Mod.derivedExtendMapDerivedCategoryAdjunction_counit_app_Qh` and
`hP = Mod.derivedProjectionMorphism_Qh_obj`.

`mapHomologicalComplex_projectionMorphism_comp_counit` is checked degreewise
on the summands `K^p ⊗ P^q` of the tensor product of complexes. On such a summand
the projection morphism on complexes is the projection formula map
`projectionHom φ` (`Mod.ιTensorObj_mapHomologicalComplex_projectionMorphism_f`).
That map is the projection morphism of `extendRestrictAdjunction φ`
(`Mod.extendRestrictAdjunction_projectionMorphism`). The adjunction is monoidal
(`Mod.isMonoidal_extendRestrictAdjunction`), so `μ_eq_projectionMorphism`
identifies the composite
`projectionHom φ (K^p) (comap φ (P^q)) ≫ comap φ (K^p ◁ ε_(P^q))` of the
projection morphism with restriction of the whiskered counit `ε` of
`extendRestrictAdjunction φ` with `μ_comap(K^p, P^q)`. On the other side
`Functor.LaxComplex.ιTensorObj_chainTensor_f` describes `chainTensor` on the
summand.

`derivedComapLaxMonoidal_μ_Q` specializes `derivedComapLaxMonoidal_μ_Qh` to
images of complexes in the homotopy category. The projection morphism and the
counit on homotopy categories are images of those on complexes
(`Mod.mapHomotopyCategory_projectionMorphism_quotient`,
`Adjunction.mapHomotopyCategory_counit_app_quotient`), and whiskering commutes
with the quotient functor (`quotient_map_whiskerLeft'`). The previous lemma then
gives `chainTensor`. Finally the comparisons are matched:
`mapDerivedCategoryFactorsh` and `mapDerivedCategoryFactors` agree on images of
complexes (`Functor.mapDerivedCategoryFactorsh_hom_app`, the other components
being identities). The tensorators of `Q` and `Qh` agree (`μ_Q_eq_μ_Qh`), and
`Qh(quotient f) = Q f` (`Qh_map_quotient_map`), both from
`Langlands.CategoryTheory.DerivedTensoratorOnComplexes`.

## Provenance

The lax monoidal structure of a right adjoint of an oplax monoidal functor is
doctrinal adjunction (G. M. Kelly, *Doctrinal adjunction*, Lecture Notes in
Math. 420 (1974)). Its expression through the projection morphism, and its
comparison with restriction of scalars on complexes, are internal. They serve
the compatibility of the specialization cone with restriction of scalars,
internal work toward the coefficient-ring tensor compatibility
`IsVanishingBaseLineTwistCoefficient` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`). SGA 7 II, Exposé XIII
(2.1.2.4), p. 100, is the source of the specialization triangle, whose third
vertex is the complex of vanishing cycles. G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), (2.5.2), p. 165, compares the three local Fourier
transforms with extension of the finite base field; it is the base-change
context of the statement served here, not a source of these identities.
