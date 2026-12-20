import Langlands.Endoscopy.Weighted.StandardLocal

/-! # Compatible invariant metrics on the real cocharacter spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- A common Euclidean model for the two metrics exists. For any frame of the
first space, invariance is equivalent to invariance of the transported frame. -/
def PairedInvariantFrameStatement.{v} {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) : Prop :=
  (∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℚ A.XQ)) ≃ₗ[ℝ] RealCocharacters A,
    InvariantFrame ρ.first e ∧ InvariantFrame ρ.second (e.trans (realPush ψ))) ∧
  ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (e : V ≃ₗ[ℝ] RealCocharacters A),
    InvariantFrame ρ.first e ↔ InvariantFrame ρ.second (e.trans (realPush ψ))

end Langlands.Endoscopy.Weighted
