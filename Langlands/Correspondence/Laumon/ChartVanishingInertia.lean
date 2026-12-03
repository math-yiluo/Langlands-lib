import Langlands.Correspondence.Laumon.VanishingInertiaAction
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-! # Inertia on a strict chart -/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Chart

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj Λ X)))

local notation "Inertia" => IntermediateField.fixingSubgroup (endUnramifiedField k)

set_option maxHeartbeats 600000 in
/-- Inertia acts trivially on the special pullback of a complex on the chart. -/
theorem normalizeIdentityPullback_specialFibreAction (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ Inertia) (hσ : (strictRingGalois σ).comp ι = ι) :
    normalizeIdentityPullback Λ (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ)
      (specialFibreAction Λ f B σ hσ) = 𝟙 _ := by
  have h := normalizeIdentityPullback_pullbackSquareComparison Λ
    (Z := (traitNearbyModel ι f).total) (t := (traitNearbyModelGalois f σ hσ).total)
    (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ)
    (strictChartGalois_of_mem_fixingSubgroup (f := f) σ hI hσ)
    (traitNearbyModelGalois f σ hσ).commSq_i (strictChartGalois_projection (f := f) σ hσ) B
  delta specialFibreAction
  revert h
  generalize_app leftDerivedUpperStarCompOfEq => d hd
  try
    generalize_app leftDerivedUpperStarCompOfEq => d' hd'
    have he : d = d' := hd.symm.trans hd'
    subst he
  generalize_app pullbackSquareComparison => c hc
  try
    generalize_app pullbackSquareComparison => c' hc'
    have he : c = c' := hc.symm.trans hc'
    subst he
  intro h
  exact h

/-- The normalized inertia action on the nearby cycles is the Galois-layer action. -/
theorem normalizeIdentityPullback_nearbyCyclesAction (σ : Gal(endGenericClosure k/endField k))
    (hI : σ ∈ Inertia) (hσ : (strictRingGalois σ).comp ι = ι) :
    normalizeIdentityPullback Λ (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ)
      (nearbyCyclesAction Λ f B σ hσ) =
      (strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
        (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B) := by
  rw [nearbyCyclesAction_of_mem_fixingSubgroup Λ (f := f) B σ hI hσ]
  exact normalizeIdentityPullback_unit_comp Λ
    (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ)
    ((strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
        (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B))

variable (φ : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj (vanishingCycles Λ (ι := ι) f B) ⟶
      vanishingCycles Λ (ι := ι) f B)

set_option maxHeartbeats 600000 in
/-- If the inertia action is trivial on the image of nearby cycles under a homological functor,
the induced vanishing-cycle endomorphism has `m`-th power the identity when the target is killed
by `m`. -/
theorem pow_normalized_vanishingAction_eq_one (hφ : IsVanishingCyclesAction Λ f B φ)
    {D : Type*} [Category* D] [Abelian D]
    (H : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι f))) ⥤ D) [H.IsHomological]
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ Inertia)
    (hσ : (strictRingGalois σ).comp ι = ι)
    (hΨ : H.map ((strictChartModel ι f).galoisLayerAction Λ (strictChartGenericPoint ι f)
      (endGenericClosure k) (inertiaGalois σ hI) (strictChartPullback Λ ι f B)) = 𝟙 _)
    (m : ℕ) (hm : m • 𝟙 (H.obj (vanishingCycles Λ (ι := ι) f B)) = 0) :
    (End.of (H.map (normalizeIdentityPullback Λ
      (strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ) (φ σ hσ)))) ^ m = 1 := by
  let es := strictChartSpecialGalois_of_mem_fixingSubgroup (f := f) σ hI hσ
  obtain ⟨θ, hθ₁, hθ₂, hθ₃⟩ := hφ.1 σ hσ
  obtain ⟨θ', h₁, h₂, h₃⟩ := exists_normalizeIdentityPullback_triangle Λ es θ
  have h₁' := h₁.trans ((congrArg (normalizeIdentityPullback Λ es) hθ₁).trans
    (normalizeIdentityPullback_specialFibreAction Λ f B σ hI hσ))
  have h₂' := (congrArg H.map (h₂.trans ((congrArg (normalizeIdentityPullback Λ es) hθ₂).trans
    (normalizeIdentityPullback_nearbyCyclesAction Λ f B σ hI hσ)))).trans hΨ
  have h₃' := h₃.trans (congrArg (normalizeIdentityPullback Λ es) hθ₃)
  exact (congrArg (fun a => (End.of (H.map a)) ^ m) h₃').symm.trans
    (pow_homology_hom₃_eq_one_of_distinguished H (chosenCoconeTriangle_distinguished _)
      θ' h₁' h₂' m hm)

end Chart

end Langlands.Henniart.Laumon
