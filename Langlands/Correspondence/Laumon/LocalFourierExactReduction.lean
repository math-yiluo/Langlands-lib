import Langlands.Correspondence.Laumon.LocalFourierExactReductionStatement
import Langlands.Correspondence.Laumon.ChartConeCoefficientLaws
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleReduction
import Langlands.Correspondence.Laumon.NearbyGenericFibreProof
import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks
import Langlands.Correspondence.Laumon.NearbyStalkInertia
import Langlands.Correspondence.Laumon.PointStalkVanishing
import Langlands.Correspondence.Laumon.ChartSpecializationConeDistinguished

/-!
# Exactness of the local Fourier transforms from their concentration in degree one

This module proves `LocalFourierExactReductionStatement`: Laumon's derivation (1987, (2.5.1),
printed p. 165) of the exactness of the three local Fourier transforms from the concentration of
the vanishing cycles of their kernels in degree one. The system of maps on vanishing cycles is
transported from the functorial cones of specialization (`localFourierConeSystem`). Its maps send
distinguished triangles to distinguished triangles (`exists_distinguished_chartConeMaps`), and the
long exact cohomology sequence of the stalks at the closed pair gives the short exact sequences
(`pointStalkCohomology_shortExact`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

open Langlands.DerivedCone

section Chart

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The functorial cones of specialization of a strict chart, with the arithmetic action and the
coefficient comparisons of the derived extension exchange. -/
abbrev chartConeSystemOfCoefficients : VanishingCyclesConeSystem ι f :=
  chartConeSystem (ι := ι) f strictTraitGenericPointsWeaklyEtale
    (fun a _ K => chartConeCoefficient f strictTraitGenericPointsWeaklyEtale a K)

/-- The specialization square of `NearbyGenericFibreComparisonStatement` extends to a morphism of
vanishing-cycles triangles over the identity and the nearby-cycles comparison. -/
theorem exists_chartVanishingTriangle_hom_comparison
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    ∃ θ : chartVanishingTriangle Λ f K ⟶ algebraicChartVanishingTriangle Λ f K,
      θ.hom₁ = 𝟙 _ ∧ θ.hom₂ = nearbyGenericFibreComparison Λ ι f K :=
  exists_chartVanishingTriangle_hom_algebraic Λ K
    (((nearbyGenericFibreComparison_spec.{u} k).2 Λ A ι X f).2.2.1 K)

/-- The maps on the chosen vanishing cycles of a strict chart transported from the functorial
cones of specialization (`chartConeSystemOfCoefficients`), with generic-fibre comparisons the
third components of chosen morphisms of triangles over the nearby-cycles comparison. -/
def chartConeMaps : VanishingCyclesMaps ι f where
  map := (chartConeSystemOfCoefficients (ι := ι) f).toMaps.map
  act := (chartConeSystemOfCoefficients (ι := ι) f).toMaps.act
  coeff := (chartConeSystemOfCoefficients (ι := ι) f).toMaps.coeff
  generic Λ _ _ K :=
    (Classical.choose (exists_chartVanishingTriangle_hom_comparison (ι := ι) f Λ K)).hom₃

/-- The maps transported from the functorial cones of specialization form a compatible system. -/
theorem chartConeMaps_isSystem : (chartConeMaps (ι := ι) f).IsSystem := by
  have hF : (chartConeMaps (ι := ι) f).IsFunctorial :=
    (chartConeSystemOfCoefficients (ι := ι) f).toMaps_isFunctorial
  have hE : (chartConeMaps (ι := ι) f).IsEquivariant :=
    (chartConeSystemOfCoefficients (ι := ι) f).toMaps_isEquivariant
      (chartConeSystem_isEquivariant f strictTraitGenericPointsWeaklyEtale _)
  have hC : (chartConeMaps (ι := ι) f).IsCoefficientCompatible :=
    (chartConeSystemOfCoefficients (ι := ι) f).toMaps_isCoefficientCompatible
      (chartConeSystem_isCoefficientCompatible f strictTraitGenericPointsWeaklyEtale)
  refine ⟨hF, hE, hC, VanishingCyclesMaps.isGenericCompatible_of nearbyGenericFibreComparison_spec
    _ hF hE hC (fun Λ _ _ K => ?_)⟩
  have h := exists_chartVanishingTriangle_hom_comparison (ι := ι) f Λ K
  exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2, rfl⟩

/-- The maps `Φ(g)` transported from the functorial cones of specialization send the first two
morphisms of a distinguished triangle to the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_chartConeMaps
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {K₁ K₂ K₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChart ι f)))} {g₁ : K₁ ⟶ K₂} {g₂ : K₂ ⟶ K₃}
    (h : ∃ c, Triangle.mk g₁ g₂ c ∈ distTriang _) :
    ∃ c, Triangle.mk ((chartConeMaps (ι := ι) f).map Λ g₁)
      ((chartConeMaps (ι := ι) f).map Λ g₂) c ∈ distTriang _ := by
  have hd := chartVanishingTriangle_distinguished (k := k) Λ (ι := ι) f
  let H := chartSpecializationCone (k := k) Λ (ι := ι) f strictTraitGenericPointsWeaklyEtale
  refine exists_distinguished_of_iso _ _ (H.functor.map g₁) (H.functor.map g₂)
    (H.thirdIso (hd K₁)) (H.thirdIso (hd K₂)) (H.thirdIso (hd K₃)) ?_ ?_
    (exists_distinguished_chartSpecializationCone (k := k) Λ (ι := ι) f
      strictTraitGenericPointsWeaklyEtale h)
  · change ((H.thirdIso (hd K₁)).hom ≫ H.functor.map g₁ ≫ (H.thirdIso (hd K₂)).inv) ≫
      (H.thirdIso (hd K₂)).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    all_goals rfl
  · change ((H.thirdIso (hd K₂)).hom ≫ H.functor.map g₂ ≫ (H.thirdIso (hd K₃)).inv) ≫
      (H.thirdIso (hd K₃)).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    all_goals rfl

end Chart

/-- The system of maps on the chosen vanishing cycles of the chart `T ×_k T' → T'` transported
from the functorial cones of specialization. -/
def localFourierConeSystem (k : Type u) [Field k] : LocalFourierSystem k :=
  ⟨chartConeMaps (ι := endStrictRingHom k) (localFourierChart k), chartConeMaps_isSystem _⟩

section Transform

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] [Fintype k] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ)) (φ : LocalFourierPhase)

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The local kernel followed by the pullback to the strict chart sends the first two morphisms
of a distinguished triangle to the first two morphisms of a distinguished triangle. -/
theorem exists_distinguished_localFourierKernel
    {C₁ C₂ C₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (puncturedEnd k .zero)) Ab.{u + 1})
        (condensedRingObj Λ (puncturedEnd k .zero)))} {a : C₁ ⟶ C₂} {b : C₂ ⟶ C₃}
    (h : ∃ c, Triangle.mk a b c ∈ distTriang _) :
    ∃ c, Triangle.mk
      (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
        ((localFourierKernel ℓ ψ φ).map a))
      (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
        ((localFourierKernel ℓ ψ φ).map b)) c ∈ distTriang _ := by
  let E := L((φ.planeMap k)^*⟦Λ⟧).obj (arithmeticFourierKernel k ℓ ψ).obj
  let : (tensorRight E).CommShift ℤ := DerivedCategory.commShiftTensorRight _ E
  have : (tensorRight E).IsTriangulated := by
    exact DerivedCategory.isTriangulated_tensorRight _ E
  have h₁ := exists_distinguished_map D((puncturedEndToTrait k .zero)_!open⟦Λ⟧) h
  have h₂ := exists_distinguished_map L((φ.inclusion k ≫ localFourierSource k)^*⟦Λ⟧) h₁
  have h₃ := exists_distinguished_map (tensorRight E) h₂
  have h₄ := exists_distinguished_map D((φ.inclusion k)_!open⟦Λ⟧) h₃
  exact exists_distinguished_map
    L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧) h₄

end Transform

section Stalk

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {k : Type u} [Field k] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A)) {F : Type u} [CommRing F]

/-- At a separably closed point, the map of degree-one stalk cohomology induced by the first
morphism of a distinguished triangle on the strict special fibre is a monomorphism when the third
vertex has no degree-zero cohomology sheaf, and the map induced by the second morphism is an
epimorphism when the first vertex has no degree-two cohomology sheaf. -/
theorem pointStalkCohomology_mono_epi (hF : IsField F)
    (hsep : letI := hF.toField; IsSepClosed F) (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    {C₁ C₂ C₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial ι f)))} {m₁ : C₁ ⟶ C₂} {m₂ : C₂ ⟶ C₃}
    (h : ∃ c, Triangle.mk m₁ m₂ c ∈ distTriang _)
    (h₃ : IsZero ((DerivedCategory.homologyFunctor _ 0).obj C₃))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor _ 2).obj C₁)) :
    Mono ((DerivedCategory.homologyFunctor _ 1).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₁))) ∧
    Epi ((DerivedCategory.homologyFunctor _ 1).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₂))) := by
  obtain ⟨c, hc⟩ := h
  let U := pointStalkCoefficientTriangle Λ x (Triangle.mk m₁ m₂ c)
  have hU : U ∈ distTriang _ := pointStalkCoefficientTriangle_distinguished Λ x _ hc
  have z₀ : IsZero ((DerivedCategory.homologyFunctor _ 0).obj U.obj₃) :=
    isZero_pointStalkCohomology Λ f C₃ hF hsep x 0 h₃
  have z₂ : IsZero ((DerivedCategory.homologyFunctor _ 2).obj U.obj₁) :=
    isZero_pointStalkCohomology Λ f C₁ hF hsep x 2 h₁
  have e₁ : Mono ((DerivedCategory.homologyFunctor _ 1).map U.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff U hU 0 1 rfl).2
      (z₀.eq_of_src _ _)
  have e₂ : Epi ((DerivedCategory.homologyFunctor _ 1).map U.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff U hU 1 2 rfl).2
      (z₂.eq_of_tgt _ _)
  exact ⟨e₁, e₂⟩

/-- At a separably closed point, the degree-one stalk cohomology of a distinguished triangle on
the strict special fibre is short exact when the third vertex has no degree-zero cohomology sheaf
and the first vertex has no degree-two cohomology sheaf. -/
theorem pointStalkCohomology_shortExact (hF : IsField F)
    (hsep : letI := hF.toField; IsSepClosed F) (x : Spec (.of F) ⟶ strictChartSpecial ι f)
    {C₁ C₂ C₃ : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
        (condensedRingObj Λ (strictChartSpecial ι f)))} {m₁ : C₁ ⟶ C₂} {m₂ : C₂ ⟶ C₃}
    (h : ∃ c, Triangle.mk m₁ m₂ c ∈ distTriang _)
    (h₃ : IsZero ((DerivedCategory.homologyFunctor _ 0).obj C₃))
    (h₁ : IsZero ((DerivedCategory.homologyFunctor _ 2).obj C₁)) :
    Function.Injective ((DerivedCategory.homologyFunctor _ 1).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₁))).hom ∧
    Function.Surjective ((DerivedCategory.homologyFunctor _ 1).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₂))).hom ∧
    LinearMap.range ((DerivedCategory.homologyFunctor _ 1).map
      (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₁))).hom =
      LinearMap.ker ((DerivedCategory.homologyFunctor _ 1).map
        (pointComplexMap Λ (L((x)^*⟦Λ⟧).map m₂))).hom := by
  have e := pointStalkCohomology_mono_epi Λ f hF hsep x h h₃ h₁
  obtain ⟨c, hc⟩ := h
  have hU := pointStalkCoefficientTriangle_distinguished Λ x _ hc
  exact ⟨(ModuleCat.mono_iff_injective _).1 e.1, (ModuleCat.epi_iff_surjective _).1 e.2,
    (DerivedCategory.HomologySequence.exact₂ _ hU 1).moduleCat_range_eq_ker⟩

end Stalk

/-- **Exactness of the local Fourier transforms from their concentration in degree one.** -/
theorem localFourierExactReduction : LocalFourierExactReductionStatement.{u} := by
  intro hconc k _ _ ℓ _ _ ψ hψ
  obtain ⟨S₀, hS₀⟩ := hconc k ℓ ψ hψ
  refine ⟨localFourierConeSystem k, fun φ V₁ V₂ V₃ a b c hT => ?_⟩
  have h₁ := exists_distinguished_localFourierKernel ℓ ψ φ ⟨c, hT⟩
  have h₂ := exists_distinguished_chartConeMaps (localFourierChart k)
    (Profinite.padicAlgClRingObj ℓ) h₁
  intro F₁ F₂
  exact pointStalkCohomology_shortExact (Profinite.padicAlgClRingObj ℓ) (localFourierChart k)
    (isField_strictResidueRing (k := k)) (isSepClosed_strictResidueRing (k := k))
    (localFourierStrictPoint k) h₂ ((hS₀ φ V₃).2.1 0 (by decide)) ((hS₀ φ V₁).2.1 2 (by decide))

end Langlands.Henniart.Laumon
