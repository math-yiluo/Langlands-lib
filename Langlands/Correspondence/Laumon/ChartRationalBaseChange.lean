import Langlands.Correspondence.Laumon.ChartBaseChangeEquivariance
import Langlands.Correspondence.Laumon.ChartVanishingBaseChangeAction
import Langlands.Correspondence.Laumon.ChartConeCoefficientLaws
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof

/-!
# Rational base change of vanishing cycles for the systems of specialization cones
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option linter.unusedSectionVars false

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

section System

variable {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The maps on the chosen vanishing cycles of a strict chart transported from the specialization
cones of `chartConeSystem` complete to a compatible system: there is a system whose maps `Φ(g)`
are the transported maps of the cone functor and whose actions are the transported actions of
the cone triangles. -/
theorem exists_isSystem_chartCone :
    ∃ S : VanishingCyclesMaps ι f, S.IsSystem ∧
      (∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        {K K' : DerivedCategory (CategoryTheory.Mod
          (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K'),
        S.map Λ g = (chartSpecializationCone Λ (ι := ι) f hW).transportMap
          (chartVanishingTriangle_distinguished Λ (ι := ι) f) g) ∧
      ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
        (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
          (condensedRingObj Λ X)))
        (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
        S.act Λ B σ hσ = (chartSpecializationCone Λ (ι := ι) f hW).transportHom
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          (chartSpecializationCone Λ (ι := ι) f hW)
          (chartVanishingTriangle_distinguished Λ (ι := ι) f)
          L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f hW B σ hσ).hom₃ := by
  have hNG := nearbyGenericFibreComparison_spec.{u}
  let S := (chartConeSystem (ι := ι) f hW (fun a _ K => chartConeCoefficient f hW a K)).toMaps
  have hF : S.IsFunctorial := VanishingCyclesConeSystem.toMaps_isFunctorial _
  have hE : S.IsEquivariant :=
    VanishingCyclesConeSystem.toMaps_isEquivariant _ (chartConeSystem_isEquivariant f hW _)
  have hC : S.IsCoefficientCompatible :=
    VanishingCyclesConeSystem.toMaps_isCoefficientCompatible _
      (chartConeSystem_isCoefficientCompatible f hW)
  have hθ : ∀ (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ]
      [IsCommMonObj Λ] (K : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
          (condensedRingObj Λ (strictChart ι f)))),
      ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
        θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
    fun Λ _ _ K => exists_chartVanishingTriangle_hom_algebraic Λ K
      (((hNG k).2 Λ A ι X f).2.2.1 K)
  let S' : VanishingCyclesMaps ι f :=
    { map := S.map
      act := S.act
      coeff := S.coeff
      generic := fun Λ _ _ K => (Classical.choose (hθ Λ K)).hom₃ }
  have hF' : S'.IsFunctorial := hF
  have hE' : S'.IsEquivariant := hE
  have hC' : S'.IsCoefficientCompatible := hC
  exact ⟨S', ⟨hF', hE', hC', VanishingCyclesMaps.isGenericCompatible_of hNG S' hF' hE' hC'
    (fun Λ _ _ K => ⟨Classical.choose (hθ Λ K), (Classical.choose_spec (hθ Λ K)).1,
      (Classical.choose_spec (hθ Λ K)).2, rfl⟩)⟩, fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl⟩

end System

section RationalBaseChange

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] (r : endRing k →+* A₁)
  (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = endStrictRingHom k)
  {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (hW : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
  {I : Type*} [Category I]
  (B : I ⥤ DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))
  (B₁ : I ⥤ DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
    (condensedRingObj Λ (chartBaseChange r f))))
  (κ : B ⋙ L((chartBaseChangeProjection r f)^*⟦Λ⟧) ≅ B₁)
  (S₀ : VanishingCyclesMaps (endStrictRingHom k) f)
  (S₁ : VanishingCyclesMaps ι₁ (chartBaseChangeMap r f))
  (t : ∀ i : I, ChartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ (B.obj i))
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
  (x₁ : Spec (.of (strictResidueRing k)) ⟶ strictChartSpecial ι₁ (chartBaseChangeMap r f))
  (hx : x₁ ≫ strictChartBaseChangeSpecial r f (endStrictRingHom k) ι₁ h =
    rationalStrictChartPoint x₀ hx₀)

/-- The comparison of stalk complexes through base changes `t i` of the vanishing-cycles
triangles with invertible third components and through `κ` is an isomorphism, when the maps of
vanishing cycles on the changed chart are the transported ones. -/
theorem isIso_chartRationalBaseChange
    (hS₁ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₁ (chartBaseChangeMap r f))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ (chartBaseChangeMap r f))))} (g : K ⟶ K'),
      S₁.map Λ g = (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f)) g)
    (ht : ∀ i : I, IsChartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ (B.obj i) (t i))
    (i : I) :
    IsIso (chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
      (t i) S₁ (κ.hom.app i) x₁ hx) :=
  isIso_chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i) (t i)
    (ht i).2.2 S₁ hS₁ (κ.hom.app i) inferInstance x₁ hx

/-- The comparison of stalk complexes through the base changes `chartBaseChangeExchange` of the
vanishing-cycles triangles and through `κ` is natural in the index, when the maps of vanishing
cycles on both charts are the transported ones. -/
theorem chartRationalBaseChange_naturality
    (hS₀ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart (endStrictRingHom k) f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChart (endStrictRingHom k) f)))} (g : K ⟶ K'),
      S₀.map Λ g = (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f) g)
    (hS₁ : ∀ {K K' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι₁ (chartBaseChangeMap r f))) Ab.{u + 1})
      (condensedRingObj Λ (strictChart ι₁ (chartBaseChangeMap r f))))} (g : K ⟶ K'),
      S₁.map Λ g = (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportMap
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f)) g)
    {i j : I} (g : i ⟶ j) :
    pointComplexMap Λ (L((rationalStrictChartPoint x₀ hx₀)^*⟦Λ⟧).map
        (S₀.map Λ (L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧).map
          (B.map g)))) ≫
      chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj j)
        (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj j)) S₁ (κ.hom.app j)
        x₁ hx =
    chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
        (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) S₁ (κ.hom.app i)
        x₁ hx ≫
      pointComplexMap Λ (L((x₁)^*⟦Λ⟧).map
        (S₁.map Λ (L((strictChartProjection ι₁ (chartBaseChangeMap r f))^*⟦Λ⟧).map
          (B₁.map g)))) := by
  exact chartBaseChangeTransformMap_naturality r f (endStrictRingHom k) ι₁ h Λ hW S₀ S₁ hS₁
    (B.map g) (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i))
    (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj j))
    (chartBaseChangeExchange_hom₃_naturality r f (endStrictRingHom k) ι₁ h Λ hW S₀ hS₀ S₁ hS₁
      (B.map g))
    (κ.hom.app i) (κ.hom.app j) (B₁.map g) (κ.hom.naturality g) x₁ hx

/-- The comparison of stalk complexes through the base changes `chartBaseChangeExchange` of the
vanishing-cycles triangles and through `κ` intertwines the arithmetic action on the original
chart with the action of the elements fixing `ι₁` on the changed chart, when the actions of `S₀`
and `S₁` are the transported actions of the cone triangles and `S₁` is equivariant. -/
theorem chartRationalBaseChange_galois
    (hA₀ : ∀ (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)))
      (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      S₀.act Λ B σ hσ = (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
        (chartSpecializationCone Λ (ι := endStrictRingHom k) f hW)
        (chartVanishingTriangle_distinguished Λ (ι := endStrictRingHom k) f)
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧) (chartActTriangle Λ f hW B σ hσ).hom₃)
    (hA₁ : ∀ (B : DerivedCategory (CategoryTheory.Mod
        (Sheaf (Scheme.ProEt.topology (chartBaseChange r f)) Ab.{u + 1})
        (condensedRingObj Λ (chartBaseChange r f))))
      (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι₁ = ι₁),
      S₁.act Λ B σ hσ =
        (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW).transportHom
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        (chartSpecializationCone Λ (ι := ι₁) (chartBaseChangeMap r f) hW)
        (chartVanishingTriangle_distinguished Λ (ι := ι₁) (chartBaseChangeMap r f))
        L((strictChartSpecialGalois (chartBaseChangeMap r f) σ hσ)^*⟦Λ⟧)
        (chartActTriangle Λ (chartBaseChangeMap r f) hW B σ hσ).hom₃)
    (hE₁ : S₁.IsEquivariant)
    (i : I) (σ : Gal(endGenericClosure k/endField k))
    (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)
    (hx₁ : x₁ ≫ strictChartSpecialGalois (chartBaseChangeMap r f) σ h₁ =
      Spec.map (CommRingCat.ofHom
        (strictResidueGalois σ : strictResidueRing k →+* strictResidueRing k)) ≫ x₁) :
    rationalPointStalkAction Λ (vanishingCycles Λ (ι := endStrictRingHom k) f (B.obj i))
        (S₀.act Λ (B.obj i)) x₀ hx₀ σ ≫
      chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
        (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) S₁
        (κ.hom.app i) x₁ hx =
    chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ (B.obj i)
        (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) S₁
        (κ.hom.app i) x₁ hx ≫
      pointStalkAction Λ (chartBaseChangeMap r f)
        (vanishingCycles Λ (ι := ι₁) (chartBaseChangeMap r f) (B₁.obj i))
        (S₁.act Λ (B₁.obj i)) x₁ σ h₁ (strictResidueGalois σ) hx₁ := by
  unfold rationalPointStalkAction
  exact pointStalkAction_comp_chartBaseChangeTransformMap r f (endStrictRingHom k) ι₁ h Λ
    (B.obj i) (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)) S₀ S₁
    (κ.hom.app i) x₁ hx σ (strictRingGalois_comp_endStrictRingHom σ) h₁
    (strictResidueGalois σ) (rationalStrictChartPoint_galois x₀ hx₀ σ) hx₁ rfl
    (strictChartBaseChangeSpecial_galois r f (endStrictRingHom k) ι₁ h σ
      (strictRingGalois_comp_endStrictRingHom σ) h₁).w
    (strictChartBaseChangeVanishing_act_comm r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i) σ
      (strictRingGalois_comp_endStrictRingHom σ) h₁ S₀ S₁ (κ.hom.app i)
      (chartBaseChangeExchange r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i)).hom₃
      (chartBaseChangeExchange_hom₃ r f (endStrictRingHom k) ι₁ h Λ hW (B.obj i))
      (hA₀ (B.obj i) σ (strictRingGalois_comp_endStrictRingHom σ))
      (hA₁ (chartBaseChangePullback r f Λ (B.obj i)) σ h₁)
      (hE₁.2 Λ (κ.hom.app i) σ h₁))

end RationalBaseChange

end Langlands.Henniart.Laumon
