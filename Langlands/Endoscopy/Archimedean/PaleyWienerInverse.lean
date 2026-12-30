import Langlands.Endoscopy.Archimedean.WeylTruncation
import Langlands.Analysis.FrechetStageGraph

/-! # Inverse continuity for finite Weyl invariants -/

noncomputable section
open Langlands.Analysis

namespace Langlands.Endoscopy.Archimedean.PW.Levi

universe l i w v u

/-- For an algebraic identification of a space covered by Fréchet stages
with the finite Weyl invariants, continuity of each forward evaluation on
each stage implies continuity of the inverse in the subspace topology. -/
def InverseContinuityStatement : Prop :=
  ∀ {L : Type l} [Finite L] {I : L → Type i} (P : ∀ a, PW.Data (I a))
    {W : Type w} [Group W] [Finite W] (ρ : W →* (Families P ≃L[ℂ] Families P))
    {Y : Type v} [AddCommGroup Y] [Module ℂ Y] [Module ℝ Y] [IsScalarTower ℝ ℂ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [LocallyConvexSpace ℝ Y]
    (B : FrechetStages.{u,v} Y) (Φ : Y ≃ₗ[ℂ] fixed P ρ),
    (∀ n (x : Point P), Continuous (fun f => values P (Φ (B.map n f)).val x)) →
    Continuous Φ.symm

end Langlands.Endoscopy.Archimedean.PW.Levi
