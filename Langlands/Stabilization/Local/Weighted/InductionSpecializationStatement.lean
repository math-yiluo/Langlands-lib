import Langlands.Stabilization.Local.Weighted.InductionSpecialization

/-! # General directions and the specialization of both perturbation systems -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- Simultaneous general position, including the inner approach at an arbitrary
point of the fine torus, and the specialization step in MW II.1.7. -/
def InductionSpecializationLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F],
  (∀ {B : Type} [Fintype B] (S : Finset (B → ℤ)), (∀ α ∈ S, α ≠ 0) →
    ∃ (m : B → ℤ) (u : ℕ → Fˣ), Tendsto u atTop (𝓝 1) ∧
      ∀ z : Torus F B, Tendsto (fun k i => z i * u k ^ m i) atTop (𝓝[generalParameters F S] z)) ∧
  (∀ {M X : SourceSpace F} {L : SourceLevi X M} {p : rationalPoints M.G}
    (A : PointPerturbation.{w} L p) (z : Torus F A.T), (𝓝[A.directions] z).NeBot) ∧
  ∀ {Λ : Type} [SemilatticeInf Λ] [OrderTop Λ] [OrderBot Λ] [Fintype Λ]
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Y : Λ → SourceSpace F} {m : Λ} (D : InductionInterval.{w,v} Y m E)
    (p : rationalPoints (Y ⊤).G), D.SpecializationCharts p → D.Specializes p

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.InductionInterval.RootComparison
#check Langlands.Stabilization.Local.Weighted.InductionInterval.SpecializationCharts
#check Langlands.Stabilization.Local.Weighted.InductionSpecializationLaws
