import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # The finite vectors in the noncompact unitary trace formula -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The given unitary action, with its given Hilbert space. -/
abbrev clozelNoncompactHilbert {n : ℕ} (P : NoncompactRepresentation n) :
    HilbertRepresentation.{0,0} (noncompactInvolution n).unitary where
  Space := P.Space
  action := P.action
  continuous_action := P.continuous_action

/-- Exponential curves have the expected matrix tangents. The finite vectors of
an irreducible unitary representation give its finite-length Harish-Chandra module. -/
def ClozelNoncompactRepresentationStatement : Prop :=
  ∀ n : ℕ,
    let R := clozelNoncompactUnitary n
    (∀ X : R.lieAlgebra, IsHarrisUnitaryTangent (fun t : ℝ => R.exp (t • X))
      (HarrisUnitaryLieAlgebra.mk X.val)) ∧
    ∀ (eK : R.maximalCompact ≃* harrisUnitaryK n Unit ())
      (eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Unit),
      (∀ k, (eK k).val = k.val) →
      (∀ (z : ℂ) (X : R.lieAlgebra), (eL (z ⊗ₜ[ℝ] X)).matrices = z • X.val) →
      ∀ P : NoncompactRepresentation n,
        let V := (clozelNoncompactHilbert P).toFrechet
        IsAdmissibleLC V.action R.maximalCompact ∧
        ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R V))
          (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R V))
          (h : IsHarishChandraModuleOf R V ρ π)
          (v : harishChandraSpace R V ≃ₗ[ℂ] (noncompactFinite n P.action).toSubmodule),
          (GKModule.ofRepresentation V ρ π h).HasFiniteLength ∧
          (∀ x, (v x).val = x.val) ∧
          (∀ k x, v (ρ k x) = (noncompactFinite n P.action).toRepresentation (eK k) (v x)) ∧
          (∀ X x, v (π X x) = P.lie (eL X) (v x))

end Langlands.RealReductive.Bridge
