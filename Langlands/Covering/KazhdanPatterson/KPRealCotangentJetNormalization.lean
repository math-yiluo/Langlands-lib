import Langlands.Analysis.Meromorphic.CompactJetIntegralPointNormalization
import Langlands.Covering.KazhdanPatterson.KPRankOneJetNormalization

/-! # Pointwise evaluation of normalized real cotangent jets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.KazhdanPatterson

open MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- The cotangent normalization on nested jets evaluates to the normalized scalar root
integral whenever the scalar endpoint values cancel in odd parity. -/
def KPRealCotangentJetNormalizationStatement : Prop :=
  ∀ (n : ℕ) (p : Fin 2) (Kθ : Compacts ℝ) (Kx : Compacts X) (qθ qx : ℕ), 1 < qθ →
    ∃ B : ℂ → compactTestJetSpace (F := Jet Kx qx) Kθ qθ →L[ℂ] Jet Kx qx,
      DifferentiableOn ℂ B {s | -1 < s.re} ∧
      ∀ J : compactTestJetSpace (F := Jet Kx qx) Kθ qθ,
        (p ≠ 0 → ∀ x,
          nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (0, x) J +
            nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (Real.pi, x) J = 0) →
        ∀ s : ℂ, 0 < s.re → ∀ x,
          compactTestJetEval Kx qx x (B s J) =
            gammaReal.denominator ((n : ℂ) * s + (p.val : ℂ)) *
              ∫ t : ℝ, cotangentMellinWeight s t *
                nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (cotangentAngle t, x) J

theorem kpRealCotangentJetNormalization : KPRealCotangentJetNormalizationStatement (X := X) := by
  intro n p Kθ Kx qθ qx hq
  obtain ⟨B, hBD, hBV⟩ :=
    kpRealRankOneJetNormalization_spec (W := ℝ) (F := Jet Kx qx) Kθ qθ id n p hq contDiff_id
  obtain ⟨_, _, hInt⟩ := hasCompactJetIntegralContinuation_cotangent (F := Jet Kx qx)
    Kθ qθ 0 hq (B := id) contDiff_id
  refine ⟨B, hBD, fun J hends s hs x => ?_⟩
  have hcancel (hp : p ≠ 0) :
      compactTestJetEval (F := Jet Kx qx) Kθ qθ (id 0) J +
        compactTestJetEval (F := Jet Kx qx) Kθ qθ (id Real.pi) J = 0 := by
    apply compactTestJetEval_separates Kx qx
    intro y
    simpa only [map_add, map_zero, nestedCompactTestJetEval, ContinuousLinearMap.comp_apply, id_eq]
      using hends hp y
  have hI : Integrable (fun t : ℝ => cotangentMellinWeight s t •
      compactTestJetEval (F := Jet Kx qx) Kθ qθ (id (cotangentAngle t)) J) :=
    (hInt s hs J).1
  rw [hBV J hcancel s hs, compactTestJetEval_smul_integral Kx qx x hI]
  simp only [map_smul, smul_eq_mul, nestedCompactTestJetEval, ContinuousLinearMap.comp_apply, id_eq]

end Langlands.KazhdanPatterson
