import Langlands.Stabilization.Local.Weighted.GeometricSystem

/-! # Extension of the integral with a system by measured presentations -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- The unique extension of the point limits in II.1.9. On a carrying set
with constant coefficients on its closure the same formula applies directly. -/
def GeometricSystemLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E) {N : Type} [PartialOrder N] [Fintype N]
    {G : N → SourceSpace F} {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L}
    (P : PointMeasures A), (∀ p, H.g.d p = P.generator p) →
    (∀ y, ‖((Y ⊤).D.ω y : ℂ)‖ = 1) →
    (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
    H.ClassInvariant → H.Compatible →
    (∀ u, H.systemIntegral P (P.combine u) = Finsupp.linearCombination ℂ (fun p => H.comparison p) u) ∧
    (∀ p, H.systemIntegral P (H.g.d p) = H.comparison p) ∧
    (∀ (δ : sourceGeom (Y ⊤)) O, Carried (M := Y ⊤) δ O → ∀ c : Submodule ℝ E → ℂ,
      (∀ p ∈ closure O, ∀ K ∈ leviSpaces H.R H.a, H.scalar p K = c K) →
      H.systemIntegral P δ = H.fixed c δ) ∧
    ∀ I : sourceGeom (Y ⊤) →ₗ[ℂ] Module.Dual ℂ (Y ⊥).tests.Q, I = H.systemIntegral P ↔
      ∀ p x, Tendsto (correctedSum H.R H.a
        (twistedCorrectionB H.a F (H.T p) (H.ρ p) (H.χ p)) (H.levels p x))
        (H.g.approach p) (𝓝 (I (H.g.d p) x))

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SystemIntervals.systemIntegral
#check Langlands.Stabilization.Local.Weighted.GeometricSystemLaws
