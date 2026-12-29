import Langlands.Stabilization.Spectral.SharpAuxiliary
import Langlands.Stabilization.Spectral.SharpRestrictionProof

/-! # The auxiliary factor has zero elliptic component -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer AdelicTwist.Stability Sharp

universe u w z

theorem Sharp.EllipticKernel.project_unit {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {D : Diagram.{u,u,w}}
    {K : Subgroup (rationalPoints G)} {W : Set D.source.Q} {θ : G ≅ G}
    {A : LocalAction θ D} (h : EllipticKernel K W A)
    (s : A.Representatives) {f : D.source.Q} (hf : A.IsUnit K f) :
    A.project s (trivialExtension θ) f ∈ W := by
  cases h with
  | ordinary B nt hc => exact hc _ ((sharpOrdinary B s f).2.2 nt hf)
  | twisted B nt hc => exact hc _ ((sharpTwisted B s f).2.2.2 nt hf)
  | restriction T hu S ht hc =>
    have hr := (sharpRestriction T hu S s f).2.2.2.2 ht
    apply hc
    funext i
    exact hr.2 ((S.row i).comp T.descend) ⟨LinearMap.proj i, fun _ => rfl⟩ hf

theorem sharpAuxiliary : SharpAuxiliaryStatement.{w,z} := by
  intro F _ _ G _ _ D K ram A M _ _ T B R V U hr _ f χ p hp hmem hχ W hW
  have hpr : p ∉ ram := fun hm => hp (hr hm)
  have hunit := EllipticKernel.project_unit hW (B.reps (.inr p)) (R.units p hpr)
  have hv : (Sum.inr p : Place F) ∉ places V := by simpa [places] using hp
  simpa only [TensorSystem.globalProject, GlobalAction.enlarge, dite_eq_right hv, hχ,
    LocalAction.project, trivialExtension] using hunit

end Langlands.Stabilization.Spectral
