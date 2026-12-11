import Langlands.Covering.KazhdanPatterson.KPRealCotangentJetNormalization
import Mathlib.MeasureTheory.Integral.Prod

/-! # Real cotangent normalization with an additional integration variable -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Set TopologicalSpace
open Langlands.Analysis Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

universe u

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type u} [MeasurableSpace Y]

local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- The real cotangent normalization on joint jets applies to angular
evaluations integrated over an additional measure space. Odd endpoint
cancellation is checked on the integrand before that integration. -/
def KPRealCotangentJetIntegralStatement (μ : Measure Y) [SigmaFinite μ] : Prop :=
  have := ‹SigmaFinite μ›
  ∀ (n : ℕ) (p : Fin 2) (Kθ : Compacts ℝ) (Kx : Compacts X) (qθ qx : ℕ), 1 < qθ →
    let Jspace := compactTestJetSpace (F := Jet Kx qx) Kθ qθ
    ∃ B : ℂ → Jspace →L[ℂ] Jet Kx qx,
      DifferentiableOn ℂ B {s | -1 < s.re} ∧
      ∀ (s : ℂ), 0 < s.re → ∀ (J : Jspace) (F : ℝ → X → Y → ℂ),
        (∀ θ ∈ Icc 0 Real.pi, ∀ x,
          nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (θ, x) J = ∫ y, F θ x y ∂μ) →
        (p ≠ 0 → ∀ x, Integrable (F 0 x) μ ∧ Integrable (F Real.pi x) μ ∧
          ∀ y, F 0 x y + F Real.pi x y = 0) →
        (∀ x, Integrable (fun z : ℝ × Y => cotangentMellinWeight s z.1 *
          F (cotangentAngle z.1) x z.2) (volume.prod μ)) →
        ∀ x, compactTestJetEval Kx qx x (B s J) =
          gammaReal.denominator ((n : ℂ) * s + (p.val : ℂ)) *
            ∫ y, (∫ t : ℝ, cotangentMellinWeight s t * F (cotangentAngle t) x y) ∂μ

theorem kpRealCotangentJetIntegral (μ : Measure Y) [SigmaFinite μ] :
    KPRealCotangentJetIntegralStatement (X := X) μ := by
  intro n p Kθ Kx qθ qx hq Jspace
  obtain ⟨T, hTD, hTV⟩ := kpRealCotangentJetNormalization (X := X) n p Kθ Kx qθ qx hq
  refine ⟨T, hTD, ?_⟩
  intro s hs J F hJ hEnds hInt x
  have hcancel (hp : p ≠ 0) (y : X) :
      nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (0, y) J +
        nestedCompactTestJetEval (F := ℂ) Kθ Kx qθ qx (Real.pi, y) J = 0 := by
    have he := hEnds hp y
    rw [hJ 0 ⟨le_rfl, Real.pi_pos.le⟩ y, hJ Real.pi ⟨Real.pi_pos.le, le_rfl⟩ y,
      ← integral_add he.1 he.2.1]
    exact integral_eq_zero_of_ae (ae_of_all _ he.2.2)
  rw [hTV J hcancel s hs x]
  apply congrArg (gammaReal.denominator ((n : ℂ) * s + (p.val : ℂ)) * ·)
  calc
    _ = ∫ t : ℝ, (∫ y, cotangentMellinWeight s t * F (cotangentAngle t) x y ∂μ) := by
      apply integral_congr_ae
      refine ae_of_all _ fun t => ?_
      dsimp only
      rw [hJ _ (Ioo_subset_Icc_self (cotangentAngle_mem_Ioo t)) x, ← integral_const_mul]
    _ = _ := integral_integral_swap (hInt x)

end Langlands.KazhdanPatterson
