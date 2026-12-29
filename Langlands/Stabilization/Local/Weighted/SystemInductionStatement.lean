import Langlands.Stabilization.Local.Weighted.SystemInduction

/-! # Measured induction and the quantitative refinement with a system -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The system variant of the lemma of II.1.7 and its refinement (12). -/
def SystemInductionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F} {m : Λ}
    {D : InductionInterval.{w,v} Y m E} (S : ScaledInterval D)
    (H : ∀ l : Λ, SystemIntervals.{w,v} (fun i : Set.Ici l => Y i.val) E)
    (K : SystemIntervals.{w,v} (fun i : Set.Iic m => Y i.val) E),
    S.Valid → (D.G ⊥).FiniteDescent → (∀ p, D.TestSplitting p) →
    (∀ l, S.LowerChart l (H l)) → S.UpperChart K →
    ∀ {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
      {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L} (P : PointMeasures A)
      {N' : Type} [PartialOrder N'] [Fintype N'] {G' : N' → SourceSpace F}
      {L' : ∀ i, SourceLevi (G' i) (Y m)} {A' : PointFamily.{w} L'} (P' : PointMeasures A'),
      (∀ p, (D.G ⊥).d p = P.generator p) → (∀ q, D.S.d q = P'.generator q) →
      (∀ y, ‖((Y ⊤).D.ω y : ℂ)‖ = 1) → (∀ y, ‖((Y m).D.ω y : ℂ)‖ = 1) →
      (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
      (∀ q, FiniteOrbits (rationalTwist (Y m).α) (closure (pointOrbit (Y m) q))) →
      (∀ l, (H l).ClassInvariant) → K.ClassInvariant →
      let g := D.G ⊥
      (∃ s : ℝ, 0 < s ∧ ∀ p, ∃ δ : sourceGeom (Y m), δ.val = D.c.dualMap (g.d p).val ∧
        ∀ x, let y := K.systemIntegral P' δ x
          Tendsto (S.phi p x) (g.approach p) (𝓝 y) ∧
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in g.approach p, ‖y - S.phi p x t‖ ≤ C * g.r p t ^ s) ∧
      ∀ d : sourceGeom (Y ⊤), ∃ δ : sourceGeom (Y m), δ.val = D.c.dualMap d.val ∧
        ∀ x, K.systemIntegral P' δ x =
          ∑ l, D.D.coeff false ⊥ ⊤ m l * (H l).systemIntegral P d (D.ct l x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.ScaledInterval.UpperChart
#check Langlands.Stabilization.Local.Weighted.SystemInductionLaws
