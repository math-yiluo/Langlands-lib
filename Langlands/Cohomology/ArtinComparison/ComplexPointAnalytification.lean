import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import Langlands.Cohomology.ArtinComparison.ProperGAGAFrameCoordinates
import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeTangent

/-! # Analytification of modules over the complex point -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace SheafOfModules

variable {C : Type*} [Category C] {D : Type*} [Category D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (eqv : C ≌ D)
  [eqv.functor.IsContinuous J K] [eqv.inverse.IsContinuous K J]
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- Pushforward of sheaves of modules along an equivalence of sites and an isomorphism of
sheaves of rings is an equivalence of categories. -/
theorem isEquivalence_pushforward_of_isIso
    (φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{u} J K).obj R) [IsIso φ] :
    (pushforward.{u} φ).IsEquivalence := by
  let adj := eqv.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u}) J K
  let ψ : R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{u} K J).obj S :=
    shAdj.unit.app R ≫ (eqv.inverse.sheafPushforwardContinuous _ _ _).map (inv φ)
  refine (pushforwardPushforwardEquivalence eqv φ ψ ?_ ?_).isEquivalence_functor
  · ext U : 2
    simp [ψ, shAdj, adj]
  · ext U : 2
    have := (inv φ).hom.naturality
    dsimp at this
    simp only [ObjectProperty.hom_inv, NatIso.isIso_inv_app] at this
    simp [ψ, shAdj, adj]
    have h := this (eqv.unit.app (unop U)).op
    simp only [Functor.comp_obj] at h
    erw [← h]
    simp [← Functor.map_comp_assoc, ← op_comp]

end SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

/-- The complex point `Spec ℂ`, as a scheme over itself. -/
abbrev complexBasePoint : Over (Spec (.of ℂ)) := Over.mk (𝟙 _)

instance : Subsingleton (complexPoints complexBasePoint) where
  allEq _ _ := (rationalPointEquiv ℂ complexBasePoint).symm.injective
    (Over.mkIdTerminal.hom_ext _ _)

instance : Subsingleton complexBasePoint.left.toTopCat := by
  change Subsingleton (PrimeSpectrum ℂ)
  infer_instance

instance : Nonempty (complexPoints complexBasePoint) :=
  ⟨rationalPointEquiv ℂ complexBasePoint (𝟙 _)⟩

instance isIso_complexPointToScheme_basePoint : IsIso (complexPointToScheme complexBasePoint) := by
  let x : complexPoints complexBasePoint := Classical.arbitrary _
  let g : complexBasePoint.left.toTopCat ⟶ complexPoints complexBasePoint :=
    TopCat.ofHom (X := complexBasePoint.left.toTopCat) (Y := complexPoints complexBasePoint)
      ⟨fun _ => x, continuous_const⟩
  exact ⟨g, by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩

instance smooth_complexBasePoint : Smooth complexBasePoint.hom :=
  inferInstanceAs (Smooth (𝟙 (Spec (.of ℂ))))

theorem complexAnalytification_bijective_basePoint (U : complexBasePoint.left.Opens) :
    Function.Bijective (complexAnalytification complexBasePoint U) := by
  refine ⟨complexAnalytification_injective complexBasePoint U, fun s => ?_⟩
  by_cases h : Nonempty (complexZariskiOpen complexBasePoint U)
  · obtain ⟨y₀⟩ := h
    let c : Γ(Spec (.of ℂ), ⊤) := (Scheme.ΓSpecIso (.of ℂ)).inv (s.1 y₀)
    have hU : U ≤ complexBasePoint.hom ⁻¹ᵁ ⊤ := fun x _ => trivial
    refine ⟨complexBasePoint.left.presheaf.map (homOfLE hU).op (complexBasePoint.hom.app ⊤ c), ?_⟩
    apply Subtype.ext
    funext y
    rw [complexAnalytification_apply, complexLocalValue_res hU _ y.2]
    unfold complexLocalValue
    rw [Langlands.AlgebraicGeometry.PointManifold.localValue_base]
    rw [show y = y₀ from Subsingleton.elim _ _]
    simp [c]
  · refine ⟨0, Subtype.ext (funext fun y => (h ⟨y⟩).elim)⟩

instance isIso_complexAnalytificationRingMap_basePoint :
    IsIso (complexAnalytificationRingMap complexBasePoint) := by
  have : IsIso (complexAnalytificationRingMap complexBasePoint).hom := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun U => ?_
    rw [ConcreteCategory.isIso_iff_bijective]
    exact complexAnalytification_bijective_basePoint U.unop
  have : IsIso ((sheafToPresheaf _ RingCat.{0}).map
      (complexAnalytificationRingMap complexBasePoint)) := this
  exact (fullyFaithfulSheafToPresheaf _ RingCat.{0}).isIso_of_isIso_map
    (complexAnalytificationRingMap complexBasePoint)

set_option backward.isDefEq.respectTransparency.types false in
instance isEquivalence_complexModuleAnalytificationRightAdjoint_basePoint :
    (complexModuleAnalytificationRightAdjoint complexBasePoint).IsEquivalence := by
  let e := asIso (complexPointToScheme complexBasePoint)
  exact @SheafOfModules.isEquivalence_pushforward_of_isIso _ _ _ _ _ _ (Opens.mapMapIso e)
    (Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map e.hom)
      (coverPreserving_opens_map e.hom))
    (Functor.isContinuous_of_coverPreserving (compatiblePreserving_opens_map e.inv)
      (coverPreserving_opens_map e.inv))
    _ _ (complexAnalytificationRingMap complexBasePoint)
    isIso_complexAnalytificationRingMap_basePoint

instance isIso_complexModuleAnalytificationAdjunction_unit_basePoint :
    IsIso (complexModuleAnalytificationAdjunction complexBasePoint).unit := by
  have := (complexModuleAnalytificationAdjunction complexBasePoint).isEquivalence_left_of_isEquivalence_right
  infer_instance

end Langlands.Cohomology.ArtinComparison
