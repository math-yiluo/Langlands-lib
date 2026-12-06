import Langlands.Correspondence.Laumon.TraitSpecializationFunctor
import Langlands.Correspondence.Laumon.TraitClosedPullbackSpecialization
import Langlands.Correspondence.Laumon.TraitLowerShriekVanishing
import Langlands.Correspondence.Laumon.TraitSectionsRestriction

/-! # The natural quotient of the arithmetic specialization triangle -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "j₀" => puncturedEndToTrait k FourierEnd.zero
local notation "f₀" => (𝟙 (endTrait k FourierEnd.zero))
local notation "ι₀" => endStrictRingHom k

section Quotient

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

private theorem isIso_sectionsRestriction (K : DΛ[Λ, T₀]) :
    IsIso (traitSectionsRestriction Λ K) :=
  isIso_traitSectionsRestriction_of_traitLowerShriekSectionsVanishing Λ
    (traitLowerShriekSectionsVanishing (k := k) Λ) K

private def counitConeExtensionIso :
    traitSpecializationGenericConeFunctor (k := k) Λ ⋙ D((j₀)_!open⟦Λ⟧) ≅
      (traitSpecializationCounitCone (k := k) Λ).functor :=
  let adj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀
  NatIso.ofComponents
    (fun K => @asIso _ _ _ _ (adj.counit.app ((traitSpecializationCounitCone (k := k) Λ).functor.obj K))
      (isIso_traitSpecializationCounitConeExtension Λ K (isIso_sectionsRestriction Λ K)))
    (fun _ => adj.counit.naturality _)

/-- The natural second arrow of the specialization triangle with its third vertex written
as a generic extension by zero. -/
def traitSpecializationCounitQuotient :
    𝟭 DΛ[Λ, T₀] ⟶ traitSpecializationGenericConeFunctor (k := k) Λ ⋙ D((j₀)_!open⟦Λ⟧) :=
  (traitSpecializationCounitCone (k := k) Λ).mor₂ ≫ (counitConeExtensionIso (k := k) Λ).inv

set_option maxHeartbeats 600000 in
/-- Under the comparison of the two generic cones, the natural quotient is the second
arrow of the chosen specialization triangle. -/
theorem traitSpecializationCounitQuotient_app_comp (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K))
    (h₀ : IsIso (traitSpecializationExtension Λ K h)) :
    (traitSpecializationCounitQuotient Λ).app K ≫
        D((j₀)_!open⟦Λ⟧).map (traitSpecializationGenericConeIso Λ K h).hom =
      traitSpecializationQuotient Λ K h h₀ := by
  let adj := derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction' Λ j₀
  let e := traitSpecializationCounitTriangleIso Λ K h
  let e₀ := (counitConeExtensionIso (k := k) Λ).app K
  have hcomm := adj.counit.naturality e.hom.hom₃
  change D((j₀)_!open⟦Λ⟧).map (traitSpecializationGenericConeIso Λ K h).hom ≫
      traitSpecializationExtension Λ K h = e₀.hom ≫ e.hom.hom₃ at hcomm
  apply (cancel_mono (traitSpecializationExtension Λ K h)).mp
  change ((((traitSpecializationCounitCone (k := k) Λ).triangle K).mor₂ ≫ e₀.inv) ≫
      D((j₀)_!open⟦Λ⟧).map (traitSpecializationGenericConeIso Λ K h).hom) ≫
        traitSpecializationExtension Λ K h =
    ((traitSpecializationCone Λ K h).mor₂ ≫ inv (traitSpecializationExtension Λ K h)) ≫
      traitSpecializationExtension Λ K h
  have hinv := e₀.inv_hom_id_assoc e.hom.hom₃
  have he : e.hom.hom₂ = 𝟙 K := by
    unfold e traitSpecializationCounitTriangleIso
    exact isoTriangleOfIso₁₂_hom_hom₂ _ _ _ _ _ _ _
  simp only [Category.assoc, hcomm, IsIso.inv_hom_id, Category.comp_id]
  let a := ((traitSpecializationCounitCone (k := k) Λ).triangle K).mor₂
  have hl := (Category.assoc a e₀.inv (e₀.hom ≫ e.hom.hom₃)).trans
    (congrArg (fun m => a ≫ m) hinv)
  have hr := (congrArg (fun m => m ≫ (traitSpecializationCone Λ K h).mor₂) he).trans
    (Category.id_comp _)
  exact hl.trans (e.hom.comm₂.trans hr)

end Quotient

variable (ℓ : ℕ) [Fact ℓ.Prime] [Finite k] [Fact (ringChar k ≠ ℓ)]

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- The natural arithmetic quotient induces an isomorphism of vanishing cycles on the
identity chart of the origin trait. -/
theorem isIso_chartConeMaps_map_traitSpecializationCounitQuotient (K : DΛ[Λℓ, T₀])
    (hK : boundedConstructible (condensedRingObj Λℓ T₀) K) :
    IsIso ((chartConeMaps (ι := ι₀) f₀).map Λℓ (L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧).map
      ((traitSpecializationCounitQuotient Λℓ).app K))) := by
  let S := chartConeMaps (ι := ι₀) f₀
  have hS := (chartConeMaps_isSystem (ι := ι₀) f₀).1
  let V : DΛ[Λℓ, strictChart ι₀ f₀] ⥤ DΛ[Λℓ, strictChartSpecial ι₀ f₀] :=
    { obj := chartVanishingCycles Λℓ f₀
      map := S.map Λℓ
      map_id := hS.2.1 Λℓ
      map_comp := hS.2.2 Λℓ }
  let F := L((strictChartProjection ι₀ f₀)^*⟦Λℓ⟧) ⋙ V
  let h := isIso_sectionsRestriction Λℓ K
  let h₀ := isIso_traitSpecializationExtension_of_isCompl Λℓ
    (isCompl_endClosedPoint_puncturedEndToTrait k FourierEnd.zero) K h
  let q := (traitSpecializationCounitQuotient Λℓ).app K
  let g := D((j₀)_!open⟦Λℓ⟧).map (traitSpecializationGenericConeIso Λℓ K h).hom
  have hq : IsIso (F.map (q ≫ g)) := by
    rw [traitSpecializationCounitQuotient_app_comp Λℓ K h h₀]
    exact isIso_chartConeMaps_map_traitSpecializationQuotient ℓ K hK h h₀
  rw [F.map_comp] at hq
  exact IsIso.of_isIso_comp_right (F.map q) (F.map g)

end Langlands.Henniart.Laumon
