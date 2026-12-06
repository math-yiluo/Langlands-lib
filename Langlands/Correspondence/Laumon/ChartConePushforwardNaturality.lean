import Langlands.Correspondence.Laumon.ChartConePushforwardExchange

/-!
# Naturality of the pushforward exchange of vanishing cycles on strict charts

The third vertex of the chosen pushforward exchange is natural for the maps of vanishing cycles
transported from the functorial cones of specialization.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone
open Langlands.CategoryTheory (FunctorialCone)
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalHasDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedMonoidalStruct
attribute [-instance] CategoryTheory.Mod.instPreadditive

namespace Langlands.Henniart.Laumon

/-- Conjugating a natural square by isomorphisms at its four corners. -/
theorem conj_naturality {D D' : Type*} [Category D] [Category D'] (Rs : D ⥤ D')
    {Z Z' P P' : D'} {W W' Q Q' : D} (x : Z ≅ P) (x' : Z' ≅ P') (m : P ⟶ P')
    (e : P ⟶ Rs.obj Q) (e' : P' ⟶ Rs.obj Q') (y : W ≅ Q) (y' : W' ≅ Q') (n : Q ⟶ Q')
    (hE : m ≫ e' = e ≫ Rs.map n) {t : Z ⟶ Rs.obj W} {t' : Z' ⟶ Rs.obj W'}
    (ht : t = x.hom ≫ e ≫ Rs.map y.inv) (ht' : t' = x'.hom ≫ e' ≫ Rs.map y'.inv) :
    (x.hom ≫ m ≫ x'.inv) ≫ t' = t ≫ Rs.map (y.hom ≫ n ≫ y'.inv) := by
  subst ht ht'
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Iso.inv_hom_id_map_assoc]
  rw [reassoc_of% hE]

/-- The third vertex of a natural transformation of triangle functors is natural. -/
theorem triangle_naturality_hom₃ {C D : Type*} [Category C] [Category D] [HasShift D ℤ]
    {F G : C ⥤ Triangle D} (E : F ⟶ G) {K K' : C} (g : K ⟶ K') :
    (F.map g).hom₃ ≫ (E.app K').hom₃ = (E.app K).hom₃ ≫ (G.map g).hom₃ := by
  rw [← Pretriangulated.comp_hom₃, ← Pretriangulated.comp_hom₃, E.naturality]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] (ι : A →+* endStrictRing k)

set_option hygiene false in
local notation "𝔻(" X ")" =>
  DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))

variable {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (v : X₁ ⟶ X₂) (hv : v ≫ f₂ = f₁)
  (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

local notation "c" => strictChartMap ι v hv
local notation "cₛ" => strictChartSpecialMap ι v hv

/-- **Naturality of the chosen pushforward exchange.** For the maps of vanishing cycles transported
from the functorial cones of specialization, the third vertices of the chosen exchanges form a
natural transformation. -/
theorem chosenChartPushforwardExchange_naturality {K K' : 𝔻(strictChart ι f₁)} (g : K ⟶ K') :
    (chartSpecializationCone (ι := ι) Λ f₂ h).transportMap
        (chartVanishingTriangle_distinguished (ι := ι) Λ f₂) (R((c)_*⟦Λ⟧).map g) ≫
        (chosenChartPushforwardExchange Λ ι v hv h K').hom₃ =
      (chosenChartPushforwardExchange Λ ι v hv h K).hom₃ ≫
        R((cₛ)_*⟦Λ⟧).map ((chartSpecializationCone (ι := ι) Λ f₁ h).transportMap
          (chartVanishingTriangle_distinguished (ι := ι) Λ f₁) g) :=
  conj_naturality R((cₛ)_*⟦Λ⟧)
    ((chartSpecializationCone (ι := ι) Λ f₂ h).thirdIso
      (chartVanishingTriangle_distinguished (ι := ι) Λ f₂ (R((c)_*⟦Λ⟧).obj K)))
    ((chartSpecializationCone (ι := ι) Λ f₂ h).thirdIso
      (chartVanishingTriangle_distinguished (ι := ι) Λ f₂ (R((c)_*⟦Λ⟧).obj K')))
    ((chartSpecializationCone (ι := ι) Λ f₂ h).functor.map (R((c)_*⟦Λ⟧).map g))
    ((strictChartConePushforwardExchange Λ ι v hv).app K).hom₃
    ((strictChartConePushforwardExchange Λ ι v hv).app K').hom₃
    ((chartSpecializationCone (ι := ι) Λ f₁ h).thirdIso
      (chartVanishingTriangle_distinguished (ι := ι) Λ f₁ K))
    ((chartSpecializationCone (ι := ι) Λ f₁ h).thirdIso
      (chartVanishingTriangle_distinguished (ι := ι) Λ f₁ K'))
    ((chartSpecializationCone (ι := ι) Λ f₁ h).functor.map g)
    (triangle_naturality_hom₃ (strictChartConePushforwardExchange Λ ι v hv) g)
    (chosenChartPushforwardExchange_hom₃ Λ ι v hv h K)
    (chosenChartPushforwardExchange_hom₃ Λ ι v hv h K')

end Langlands.Henniart.Laumon
