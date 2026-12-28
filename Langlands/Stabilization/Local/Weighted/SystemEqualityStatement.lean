import Langlands.Stabilization.Local.Weighted.GeometricSystem
import Langlands.LocalField.CharZeroPadicRealization

/-! # Equality with the ordinary measured integral for unit rescalings -/

noncomputable section
open Classical Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer Twisted
open GMFamily Endoscopy.Weighted Endoscopy.Weighted.LogGerm LocalField CharZeroLocalField
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

universe w v

/-- MW II.1.9, remark and lemma after (6), in common measured charts.
At good primes the ordinary interval bound is supplied on each centralizer ray. -/
def SystemEqualityLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Λ : Type} [SemilatticeInf Λ]
    [OrderTop Λ] [OrderBot Λ] [Fintype Λ] {E : Type v} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Y : Λ → SourceSpace F}
    (H : SystemIntervals.{w,v} Y E) {N : Type} [PartialOrder N] [Fintype N]
    {G : N → SourceSpace F} {L : ∀ i, SourceLevi (G i) (Y ⊤)} {A : PointFamily.{w} L}
    (P : PointMeasures A), (∀ p, H.g.d p = P.generator p) →
    (∀ y, ‖((Y ⊤).D.ω y : ℂ)‖ = 1) →
    (∀ p, FiniteOrbits (rationalTwist (Y ⊤).α) (closure (pointOrbit (Y ⊤) p))) →
    H.Compatible →
    ((∀ p, H.T p = H.U p ∧ ∀ β ∈ H.U p, H.ρ p β = H.τ p β) ∨
      (6 < residueChar F ∧ ∀ p, 0 ∉ H.U p ∧
        (∀ x ∈ H.T p, ∃ β ∈ H.U p, ∃ s : ℚ, 0 < s ∧
          residueNormalizedAbsoluteValue F (s : F) = 1 ∧ x = (s : ℝ) • β) ∧
        (∀ β ∈ H.U p, ∃ δ ∈ H.U p, ∀ z ∈ rationalRay (H.U p) β,
          ∃ n : ℕ, 0 < n ∧ n ≤ 6 ∧ z = n • δ))) →
    (∀ p, ∀ᶠ t in H.g.approach p, twistedCorrectionB H.a F (H.T p) (H.ρ p) (H.χ p) t =
      twistedCorrectionB H.a F (H.U p) (H.τ p) (H.χ p) t) ∧
    (∀ p, twistedComparisonAtOne H.a F (H.T p) (H.U p) (H.ρ p) (H.τ p) (H.χ p) = 1) ∧
    H.ClassInvariant ∧ H.systemIntegral P = ((H.D ⊤).G ⊥).I.row

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.SystemEqualityLaws
