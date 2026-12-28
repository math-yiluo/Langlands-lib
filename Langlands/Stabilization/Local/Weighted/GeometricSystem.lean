import Langlands.Stabilization.Local.Weighted.MeasuredSystem
import Langlands.Stabilization.Local.TwistedGeometric

/-! # The comparison on geometric distributions -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

namespace SystemIntervals

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E)

/-- The scalar comparison coefficients in II.1.9(5). -/
def scalar (p : rationalPoints (Y ⊤).G) (K : Submodule ℝ E) : ℂ :=
  leviCorrection H.R H.a K
    (twistedComparisonAtOne H.a F (H.T p) (H.U p) (H.ρ p) (H.τ p) (H.χ p))

/-- Conjugacy compatibility is only required on the actual Levi spaces. -/
def ClassInvariant : Prop :=
  ∀ p q, q ∈ pointOrbit (Y ⊤) p → ∀ K ∈ leviSpaces H.R H.a, H.scalar q K = H.scalar p K

/-- The linear comparison with coefficients held fixed, useful on sets
with common comparison data. -/
def fixed (c : Submodule ℝ E → ℂ) : sourceGeom (Y ⊤) →ₗ[ℂ] Module.Dual ℂ (Y ⊥).tests.Q :=
  ∑ K ∈ leviSpaces H.R H.a, c K •
    (((H.D (H.index K)).S.I.integral.comp (H.D (H.index K)).c.dualMap).comp
      (sourceGeom (Y ⊤)).subtype)

/-- Extend the point formula using the measured presentation. -/
def systemIntegral {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
    {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L} (P : PointMeasures A) :
    sourceGeom (Y ⊤) →ₗ[ℂ] Module.Dual ℂ (Y ⊥).tests.Q :=
  (Finsupp.linearCombination ℂ (fun p => H.comparison p)).comp P.coefficients

end SystemIntervals
end Langlands.Stabilization.Local.Weighted
