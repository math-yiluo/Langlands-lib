import Langlands.Global.GeneralLinearResidualDatumDominantResidue

/-! # Evaluation and integrability of first jumps on their raised charts -/
noncomputable section
open Filter Langlands.Analysis MeasureTheory Set NumberField
open scoped Topology
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual.DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {α : Type*}
    (C : DatumGramContour F a d hd) (hc : C.HasCorootChart)
    (g : Fin C.l → (Fin b → ℂ) → ℂ) (L : Fin b → α) (G : Fin C.l → (Fin b → ℂ) → ℂ)
local notation "Z" => (Fin b → ℂ)
local notation "Y" => (Fin b → ℝ)

/-- A particular simultaneous clearing witnessing `HasDominantBounds`. -/
def IsDominantNumerator : Prop :=
  let P := coordinateDifferenceProduct (dominantPairs L) 1
  (∃ U : Set Z, IsOpen U ∧ (∀ s : Z, Antitone (fun i => (s i).re) → s ∈ U) ∧
    ∀ i, DifferentiableOn ℂ (G i) U ∧ ∀ s ∈ U, P s ≠ 0 → G i s = P s * g i s) ∧
  ∀ R : ℝ, ∃ (A : ℝ) (N : ℕ), 0 ≤ A ∧ ∀ s : Z, Antitone (fun i => (s i).re) →
    (∀ i, |(s i).re| ≤ R) → ∀ i, ‖G i s‖ ≤ A * (1 + ‖s‖) ^ N

/-- Grouped entry for the cofactor quotients, before applying the scalar
from contour shift and change of Euclidean measure. -/
def dominantEntry (f : Y → ℂ) (j h : Fin b) (B : HeightIntervalChart b) (y : B.Centre) : Y → Y → ℂ :=
  B.groupedEntry y (C.blockSum hc f (fun i => dominantResidue L j h (G i)))

variable {C hc g L G} {j h : Fin b} {z : Fin b → ℝ} {B : HeightIntervalChart b} {y : B.Centre}
    {f : (Fin b → ℝ) → ℂ}

theorem hasDominantBounds_iff : C.HasDominantBounds g L ↔ ∃ G, C.IsDominantNumerator g L G := by
  constructor
  · rintro ⟨U, G, ho, hu, hG, hb⟩
    exact ⟨G, ⟨U, ho, hu, hG⟩, hb⟩
  · rintro ⟨G, ⟨U, ho, hu, hG⟩, hb⟩
    exact ⟨U, G, ho, hu, hG, hb⟩

namespace IsDominantNumerator
variable (H : C.IsDominantNumerator g L G) (hz : IsDominantWall L j h z)
include H hz

theorem transverseResidue_eq (hb : 0 < b) {s : Fin b → ℂ} (hs : ∀ i, (s i).re = z i)
    (hgap : s j - s h = 1) (i : Fin C.l) :
    (datumSingletonChart d hb).transverseResidue j h (g i) s = dominantResidue L j h (G i) s := by
  obtain ⟨U, ho, hU, hG⟩ := H.1
  have hu := ho.mem_nhds (hU s (by rw [funext hs]; exact hz.1.antitone))
  exact (hz.tendsto_residue (d := d) hb hs hgap
    ((hG i).1.continuousOn.continuousAt hu) (eventually_of_mem hu (hG i).2)).limUnder_eq

variable (hy : ∀ v i, (B.planeParameter y v i).re = z i)
include hy

/-- The quotient restricted to the wall plane is measurable and grows at
most polynomially in the imaginary coordinates of that plane. -/
theorem polynomiallyBounded_residue (i : Fin C.l) :
    IsPolynomiallyBoundedCoefficient (fun v => dominantResidue L j h (G i) (B.planeParameter y v)) := by
  have hanti (v) : Antitone (fun k => (B.planeParameter y v k).re) := by
    rw [funext (hy v)]
    exact hz.1.antitone
  obtain ⟨U, _, hU, hG⟩ := H.1
  obtain ⟨δ, hδ, hQ⟩ := hz.cofactor_bound
  have hcont : Continuous (fun v => dominantResidue L j h (G i) (B.planeParameter y v)) := by
    have hq : Continuous (dominantCofactor L j h) := by
      unfold dominantCofactor coordinateDifferenceProduct
      fun_prop
    exact ((hG i).1.continuousOn.comp_continuous (B.continuous_planeParameter y)
      (fun v => hU _ (hanti v))).div (hq.comp (B.continuous_planeParameter y))
      (fun v => norm_pos_iff.mp (hδ.trans_le (hQ _ (hy v))))
  obtain ⟨A, N, hA, hbound⟩ := H.2 ‖z‖
  let K := 1 + ‖B.planeParameter y 0‖
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨hcont.measurable, A * K ^ N / δ, N, by positivity, fun v => ?_⟩
  have hg := hbound _ (hanti v) (fun k => by rw [hy v k]; exact norm_le_pi_norm z k) i
  change ‖G i (B.planeParameter y v) / dominantCofactor L j h (B.planeParameter y v)‖ ≤ _
  rw [norm_div, div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ hδ (hQ _ (hy v))
  refine hg.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (B.one_add_norm_planeParameter_le y v) N) hA).trans_eq ?_)
  rw [mul_pow, mul_assoc]

theorem integrable_residue (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hs : HasCompactSupport f) (i : Fin C.l) :
    Integrable (C.weightedPlaneKernel i B f y (fun v => dominantResidue L j h (G i) (B.planeParameter y v))) := by
  obtain ⟨hm, A, N, hA, ha⟩ := H.polynomiallyBounded_residue hz hy i
  exact C.integrable_weightedPlaneKernel hf hs i B hB y hm.aestronglyMeasurable hA N ha

theorem dominantEntry_eq_sum (hc : C.HasCorootChart) (hB : B.MatchesRanks d)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    C.dominantEntry hc L G f j h B y = ∑ i, B.planeEntry y (C.weylOrder hc i)
      (C.weightedPlaneKernel i B f y (fun v => dominantResidue L j h (G i) (B.planeParameter y v))) := by
  exact B.groupedPlanePairing_eq_sum Finset.univ y (C.weylOrder hc) _
    (fun i _ => H.integrable_residue hz hy hB hf hs i) (fun _ _ => Eventually.of_forall fun _ => rfl)

/-- Evaluate a singleton jump in the original spectral slots. -/
theorem joinedBlockEntry_eq (hc : C.HasCorootChart) (hb : 0 < b)
    (hgap : ∀ v, B.planeParameter y v j - B.planeParameter y v h = 1) :
    C.joinedBlockEntry hc g f (datumSingletonChart d hb) j h B y =
      (2 * Real.pi : ℂ) • (√((1 : ℝ) / 2) : ℂ) • C.dominantEntry hc L G f j h B y := by
  have he : B.groupedEntry y (C.blockSum hc f (fun i =>
      (datumSingletonChart d hb).transverseResidue j h (g i))) = C.dominantEntry hc L G f j h B y := by
    unfold dominantEntry HeightIntervalChart.groupedEntry
    apply congrArg groupedPlanePairing
    funext p q v
    unfold blockSum
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (fun t => C.laplaceWeight f i (B.planeParameter y v) * t *
      weylHeightTest (C.weylOrder hc i) p q (B.planeParameter y v))
      (H.transverseResidue_eq hz hb (hy v) (hgap v) i)
  unfold joinedBlockEntry
  rw [he]
  change (2 * Real.pi : ℂ) •
    (√(((1 : ℕ) : ℝ) * (1 : ℕ) / (((1 : ℕ) : ℝ) + (1 : ℕ))) : ℂ) • C.dominantEntry hc L G f j h B y = _
  norm_num

end IsDominantNumerator
end Langlands.Global.GeneralLinearResidual.DatumGramContour
