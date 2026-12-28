import Langlands.Stabilization.Local.Weighted.ScaledInduction

/-! # Direct limit in the induction lemma for systems -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The direct limit and uniform exponent for the right side of the
induction lemma, in the system variant of II.1.7(12). -/
def ScaledInductionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    {D : InductionInterval.{w,v} Y m E} (S : ScaledInterval D)
    (H : ∀ l : Λ, SystemIntervals.{w,v} (fun i : Set.Ici l => Y i.val) E),
    S.Valid → (D.G ⊥).FiniteDescent → (∀ p, D.TestSplitting p) →
    (∀ l, S.LowerChart l (H l)) →
    ∃ s : ℝ, 0 < s ∧ ∀ (p : rationalPoints (Y ⊤).G) (x : (Y ⊥).tests.Q),
      let g := D.G ⊥
      let y := ∑ l, D.D.coeff false ⊥ ⊤ m l * (H l).comparison p (D.ct l x)
      (∀ᶠ t in g.approach p, S.phi p x t =
        ∑ l, D.D.coeff false ⊥ ⊤ m l * ∑ k, S.coeff p k t * D.level p l k x t) ∧
      Tendsto (S.phi p x) (g.approach p) (𝓝 y) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in g.approach p, ‖y - S.phi p x t‖ ≤ C * g.r p t ^ s

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ScaledInterval.Valid
#check Langlands.Stabilization.Local.Weighted.ScaledInterval.LowerChart
#check Langlands.Stabilization.Local.Weighted.ScaledInductionLaws
