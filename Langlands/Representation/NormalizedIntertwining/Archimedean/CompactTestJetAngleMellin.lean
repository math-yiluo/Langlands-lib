import Langlands.Analysis.Meromorphic.CompactTestJetSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealCotangentMellin

/-! # The real rank-one Mellin numerator in finite test jets -/

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 10000
set_option maxHeartbeats 1200000

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

open Langlands.Analysis (compactTestJetSpace compactTestJetSlice compactTestJetEval
  compactTestJetEval_slice contDiffOn_compactTestJetSlice isClosed_compactTestJetSpace)
open Langlands.Archimedean.RealSwapLandingRankOne (cotan cotan_image cotan_injOn)
open Langlands.TruncatedMellin (denominator)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The real angle numerator with its right variable in a fixed compact test jet space. -/
def compactTestJetAngleNumerator (K : Compacts V) (q N : ℕ) {F : ℝ × V → ℂ}
    (hF : ContDiff ℝ ∞ F)
    (hK : ∀ θ : ℝ, EqOn (fun y => F (θ, y)) 0 (K : Set V)ᶜ) :
    ℂ → compactTestJetSpace (F := ℂ) K q :=
  angleNumerator N (compactTestJetSlice K q (s := univ) hF.contDiffOn (fun θ _ => hK θ))

/-- A smooth real angle amplitude with fixed compact support in the right
variable gives a holomorphic numerator in the finite jet norm. Point evaluations
recover the corresponding cleared scalar integrals on the convergence half-plane. -/
theorem compactTestJetAngleNumerator_spec (K : Compacts V) (q N : ℕ) {F : ℝ × V → ℂ}
    (hF : ContDiff ℝ ∞ F) (hK : ∀ θ : ℝ, EqOn (fun y => F (θ, y)) 0 (K : Set V)ᶜ)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {u : Z → ℂ} (hu : Differentiable ℂ u)
    {G : Z → ℝ × V → ℂ}
    (hAmp : ∀ ν, 0 < (u ν).re → ∀ y,
      HasCotangentAmplitude (fun x => G ν (x, y)) (fun θ => F (θ, y)) (u ν)) :
    DifferentiableOn ℂ (fun ν => compactTestJetAngleNumerator K q N hF hK (u ν))
        {ν | -((N + 1 : ℕ) : ℝ) < (u ν).re} ∧
      ∀ ν, 0 < (u ν).re → ∀ y,
        Integrable (fun x : ℝ => G ν (x, y)) ∧
          compactTestJetEval K q y (compactTestJetAngleNumerator K q N hF hK (u ν)) =
            denominator (N + 1) (u ν) • ∫ x, G ν (x, y) := by
  let J := compactTestJetSpace (F := ℂ) K q
  have hComplete : CompleteSpace J :=
    (isClosed_compactTestJetSpace (F := ℂ) K q).isComplete.completeSpace_coe
  let B : ℝ → J := compactTestJetSlice K q (s := univ) hF.contDiffOn (fun θ _ => hK θ)
  have hB : ContDiff ℝ ∞ B :=
    contDiffOn_univ.mp (contDiffOn_compactTestJetSlice K q isOpen_univ hF.contDiffOn (fun θ _ => hK θ))
  have hb (θ : ℝ) (y : V) : compactTestJetEval K q y (B θ) = F (θ, y) :=
    compactTestJetEval_slice K q (s := univ) hF.contDiffOn (fun θ _ => hK θ) (mem_univ θ) y
  have hBN : ContDiff ℝ (N + 1) B := hB.of_le (by simp)
  refine ⟨(differentiableOn_angleNumerator N hBN).comp hu.differentiableOn (fun _ h => h), ?_⟩
  intro ν hν
  let θ := Function.invFunOn cotan (Ioo 0 Real.pi)
  let C (x : ℝ) : J := (Real.sin (θ x) : ℂ) ^ (u ν + 1) • B (θ x)
  have hC : HasCotangentAmplitude C B (u ν) := by
    intro a ha
    unfold C θ
    rw [cotan_injOn.leftInvOn_invFunOn ha]
  have hi := hC.integrable hB.continuous hν
  have hnum := @HasCotangentAmplitude.numerator_eq_smul_integral J _ _ hComplete N _ _ _ hC hBN hν
  intro y
  let e : J →L[ℂ] ℂ := compactTestJetEval K q y
  have he (x : ℝ) : e (C x) = G ν (x, y) := by
    have hx : x ∈ cotan '' Ioo 0 Real.pi := cotan_image.symm ▸ mem_univ x
    have hθ : θ x ∈ Ioo 0 Real.pi := Function.invFunOn_mem hx
    have hcot : cotan (θ x) = x := Function.invFunOn_eq hx
    change e ((Real.sin (θ x) : ℂ) ^ (u ν + 1) • B (θ x)) = _
    rw [map_smul, show e (B (θ x)) = F (θ x, y) from hb _ _, ← hAmp ν hν y _ hθ, hcot]
  have heInt := e.integrable_comp hi
  change Integrable (fun x => G ν (x, y)) ∧ e (angleNumerator N B (u ν)) = _
  refine ⟨heInt.congr (Filter.Eventually.of_forall he), ?_⟩
  rw [hnum, map_smul]
  congr 1
  have hcomm :=
    @ContinuousLinearMap.integral_comp_comm ℝ J ℂ _ _ ℂ _ _ _ _ _ _ _ _ hComplete e C hi
  exact hcomm.symm.trans (integral_congr_ae (Filter.Eventually.of_forall he))

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
