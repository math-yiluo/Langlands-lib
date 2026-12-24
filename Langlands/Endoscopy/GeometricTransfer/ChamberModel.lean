import Langlands.Endoscopy.GeometricTransfer.ArchChamber
import Langlands.Endoscopy.GeometricTransfer.JetSplitting
import Langlands.Endoscopy.GeometricTransfer.KJet

/-! # Regular directions as coordinates and as generators of supported distributions -/

noncomputable section
open Topology Set
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer

/-- Unconstrained coefficient families with their product topology. -/
def JetModel.unrestricted (I : Type*) : JetModel (I → ℂ) where
  Space := I → ℂ
  loc := LinearMap.id
  onto := Function.surjective_id
  Index := I
  coeff := ContinuousLinearMap.id ℂ _
  closed := IsClosedEmbedding.id

theorem JetDual.span_of_injective {E I : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (realized : JetDual.Realized E) (c : I → E →L[ℂ] ℂ)
    (inj : Function.Injective (ContinuousLinearMap.pi c)) :
    Submodule.span ℂ (Set.range c) = ⊤ := by
  rw [← JetDual.ann_vanishing realized (Submodule.span ℂ (Set.range c)), eq_top_iff]
  intro f _ x hx
  have hzero : x = 0 := by
    apply inj
    rw [map_zero]
    funext i
    exact hx _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [hzero, map_zero]

namespace ArchOrbital
universe u v w
variable {A : ArchOrbital.{u,v,w}} {S : Set A.X} (J : A.Coefficients S)

namespace Ray
open JetDual
variable {D : Type*} (rays : D → A.Ray) (h : ∀ d, (rays d).Over S)
  (inj : Function.Injective (coordinates rays h))

/-- The directional coefficients give a closed realization whenever they separate
and some closed realization of the localized test space is known. -/
def model (inj : Function.Injective (coordinates rays h)) : A.Coefficients S where
  Index := D × ℕ
  read := coordinates rays h
  closed := J.model.closedEmbedding (JetModel.unrestricted (D × ℕ)) (coordinates rays h) inj

include J inj in
theorem span_localRead :
    Submodule.span ℂ (Set.range fun p : D × ℕ => (rays p.1).localRead (h p.1) p.2) = ⊤ :=
  span_of_injective J.model.realized (fun p : D × ℕ => (rays p.1).localRead (h p.1) p.2) inj

include J h inj in
theorem span_read :
    Submodule.span ℂ (Set.range fun p : D × ℕ => (rays p.1).read p.2) = A.supported S := by
  let L := (A.supported S).subtype.comp (A.supportedEquiv S).toLinearMap
  have hm := congrArg (Submodule.map L) (span_localRead J rays h inj)
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype] at hm
  exact hm

end Ray

namespace Chamber
open RayJet
variable {D : Type} (charts : D → A.Chamber)
  (hS : ∀ d (v : (charts d).Ω), ((charts d).ray v).Over S)

/-- A closed model using only the open patches of regular directions. -/
def model
    (full : ∀ x, (∀ d n, homogeneous ((charts d).extend x) n = 0) → A.localize S x = 0) :
    A.Coefficients S :=
  Ray.model J (fun p : Σ d, (charts d).Ω => (charts p.1).ray p.2) (fun p => hS p.1 p.2)
    (regular_injective charts hS full)

include J hS in
theorem span_regular
    (full : ∀ x, (∀ d n, homogeneous ((charts d).extend x) n = 0) → A.localize S x = 0) :
    Submodule.span ℂ (Set.range fun p : (Σ d, (charts d).Ω) × ℕ =>
      ((charts p.1.1).ray p.1.2).read p.2) = A.supported S :=
  Ray.span_read J (fun p : Σ d, (charts d).Ω => (charts p.1).ray p.2) (fun p => hS p.1 p.2)
    (regular_injective charts hS full)

end Chamber
end ArchOrbital
end Langlands.Endoscopy.GeometricTransfer
