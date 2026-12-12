import Langlands.Algebra.FiniteDimensionalLieHighestWeight
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.Archimedean.AdmissibleTensorCovariants

/-! # The contragredient of a finite-dimensional Harish-Chandra module -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The algebraic dual of a finite-dimensional Harish-Chandra module has the
contragredient compact and Lie actions. -/
def finiteDual (X : GKModule.{u, v, w} R) [FiniteDimensional ℂ X.Space] : GKModule.{u, v, w} R where
  Space := Module.Dual ℂ X.Space
  compactAction := X.compactAction.dual
  lieAction := dualLieRepresentation X.lieAction
  compatible := by
    refine ⟨fun f => ?_, continuous_dual_coefficients X.compactAction X.compatible.2.1, ?_, ?_⟩
    · change FiniteDimensional ℂ (FiniteVectors.orbitSpan X.compactAction.dual f)
      infer_instance
    · intro γ Z hγ f ℓ
      obtain ⟨x, rfl⟩ := (Module.evalEquiv ℂ X.Space).surjective ℓ
      change HasDerivAt (fun t => f (X.compactAction (γ t)⁻¹ x)) (-f (X.lieAction Z x)) 0
      have hInv : R.harishChandraPair.IsTangent (fun t => (γ t)⁻¹) (-Z) :=
        R.isPairTangent_inv hγ
      simpa only [map_neg, LinearMap.neg_apply] using
        X.compatible.2.2.1 (fun t => (γ t)⁻¹) (-Z) hInv x f
    · intro k Z f
      ext x
      change -f (X.lieAction Z (X.compactAction k⁻¹ x)) =
        -f (X.compactAction k⁻¹ (X.lieAction (R.harishChandraPair.ad k Z) x))
      have had : R.harishChandraPair.ad k⁻¹ (R.harishChandraPair.ad k Z) = Z := by
        change (R.harishChandraPair.ad k⁻¹ * R.harishChandraPair.ad k) Z = Z
        rw [← map_mul, inv_mul_cancel, map_one]
        rfl
      rw [X.compatible.2.2.2, had]

end Langlands.RealReductive.GKModule
