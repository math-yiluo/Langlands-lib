import Langlands.Global.GeneralLinearResidualDatumMatching
import Langlands.Global.GeneralLinearResidualGramGrowth

/-! # Growth bounds at a common endpoint of unit gaps -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped InnerProductSpace ComplexConjugate Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {k : Fin b} {p r : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

theorem norm_heightShiftCharacter_heightStep (k : Fin b) (t : ℝ) (s : Z) :
    ‖heightShiftCharacter (heightStep k t) s‖ = Real.exp (-(s k).re * t) := by
  simp [heightShiftCharacter, heightStep, Pi.single_apply, apply_ite Complex.ofReal, mul_ite, Complex.norm_exp]

theorem norm_weylHeightTest_step (τ : Equiv.Perm (Fin b)) (y z : Y) (s : Z) (k : Fin b) (p t : ℝ) :
    ‖weylHeightTest τ (y + heightStep k (-p * t)) (z + heightStep k (-p * t)) s‖ =
      ‖weylHeightTest τ y z s‖ * Real.exp (p * ((s k).re - (s (τ k)).re) * t) := by
  have hn : -(heightStep k (-p * t)) = heightStep k (p * t) := by
    funext l
    by_cases he : l = k <;> simp [heightStep, he]
  simp only [weylHeightTest, neg_add, hn, heightShiftCharacter_add, Pi.mul_apply, norm_mul,
    norm_heightShiftCharacter_heightStep, Function.comp_apply]
  rw [show p * ((s k).re - (s (τ k)).re) * t =
    -(s k).re * (-p * t) + -(s (τ k)).re * (p * t) by ring, Real.exp_add]
  ring

theorem HeightIntervalChart.planeEntry_growth (B : HeightIntervalChart b) (x : B.Centre)
    (τ : Equiv.Perm (Fin b)) (G : IntervalCentreEuclideanSpace B.m B.d → ℂ)
    (h : p * (B.realSlots x k - B.realSlots x (τ k)) ≤ r) :
    B.planeEntry x τ G ∈ gramGrowth k p r := by
  rw [mem_gramGrowth]
  intro y z
  let c := ‖weylHeightTest τ y z (B.planeParameter x 0)‖
  refine ⟨(∫ v, ‖G v‖) * c, mul_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (norm_nonneg _), fun t ht => ?_⟩
  rw [planeEntry, Complex.norm_conj]
  apply (norm_integral_le_integral_norm _).trans
  have he (v) : ‖G v * weylHeightTest τ (y + heightStep k (-p * t)) (z + heightStep k (-p * t))
      (B.planeParameter x v)‖ = ‖G v‖ * c * Real.exp (p * (B.realSlots x k - B.realSlots x (τ k)) * t) := by
    rw [norm_mul, norm_weylHeightTest_step, B.planeParameter_re_realSlots,
      B.planeParameter_re_realSlots, ← mul_assoc]
    congr 2
    exact norm_weylHeightTest_eq τ y z fun i =>
      (B.planeParameter_re_realSlots _ _ i).trans (B.planeParameter_re_realSlots _ _ i).symm
  simp only [he, integral_mul_const]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h ht))
    (mul_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (norm_nonneg _))

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}
namespace DatumGramContour
variable {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}

omit [CompactSpace (AdeleQuotient F)] in
theorem groupedEntry_growth (hc : C.HasCorootChart) {B : HeightIntervalChart b} {x : B.Centre}
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)))
    (h : ∀ i, p * (B.realSlots x k - B.realSlots x (C.weylOrder hc i k)) ≤ r) :
    B.groupedEntry x (C.blockSum hc f g) ∈ gramGrowth k p r := by
  let K := fun i => C.weightedPlaneKernel i B f x (fun v => g i (B.planeParameter x v))
  have hK (i : Fin C.l) (_ : i ∈ Finset.univ) : Integrable (K i) := by
    obtain ⟨hm, M, N, hM, hn⟩ := hg i
    exact C.integrable_weightedPlaneKernel hf hs i B hB x hm.aestronglyMeasurable hM N hn
  unfold HeightIntervalChart.groupedEntry
  rw [B.groupedPlanePairing_eq_sum Finset.univ x (C.weylOrder hc) K hK
    (G := fun y z v => C.blockSum hc f g y z (B.planeParameter x v))
    (fun _ _ => Filter.Eventually.of_forall fun _ => rfl)]
  exact Submodule.sum_mem _ fun i _ => B.planeEntry_growth _ _ _ (h i)

end DatumGramContour
open DatumGramContour

/-- Every matching inversion bounds the signed gap in slot `k` on its wall. -/
def HasMatchingGapBound {α : Type*} (L : Fin b → α) (s : Z) (k : Fin b) (p r : ℝ) : Prop :=
  ∀ (w : Equiv.Perm (Fin b)) (j h : Fin b), MatchesDatumWall L s w j h →
    ∀ x : Y, x j - x h = 1 → p * (x k - x (w.symm k)) ≤ r

theorem HasDatumPacketEvaluation.matching_bound (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (hr : 0 ≤ r) (h : HasMatchingGapBound (sourceLabels S) s k p r) :
    2 * p * (s k).re ≤ r := by
  suffices hv : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (V : Y → E) (w : E), (∀ y, ⟪w, V y⟫_ℂ = heightShiftCharacter y s) ∧
      (fun y z => ⟪V y, V z⟫_ℂ) ∈ evaluatedGramGrowth s k p r by
    obtain ⟨E, _, _, V, w, hp, hG⟩ := hv
    exact slope_le_of_evaluatedGramGrowth w hp hG
  refine ⟨_, _, _, H.gram hb (evaluatedGramGrowth s k p r) ?_ ?_⟩
  · intro C hc hb' g hg f hf hs
    apply gramGrowth_le_evaluated
    apply groupedEntry_growth hc (HeightIntervalChart.datumSingletonChart_matches d hb') hf hs
      (hg.imaginary_plane hb')
    intro i
    have hz (j : Fin b) : (datumSingletonChart d hb').realSlots 0 j = 0 :=
      ((datumSingletonChart d hb').planeParameter_re_realSlots 0 0 j).symm.trans (singleton_re hb' 0 0 j)
    simpa only [hz, sub_self, mul_zero] using hr
  · intro C hc hb' g R hg _ f hf hs X hX j l v hv
    apply hv.mem_of_matching hg.1 hX hf hs (fun _ hsep => hsep.growth _ _ _)
    intro i hi B x hx
    apply gramGrowth_le_evaluated
    apply B.planeEntry_growth
    apply h _ _ _ hi
    rw [← B.planeParameter_re_realSlots x 0, ← B.planeParameter_re_realSlots x 0,
      ← Complex.sub_re, hx, Complex.one_re]

theorem HasDatumPacketEvaluation.common_first_bound (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (h : ∀ i j, i < j → s i - s j = 1 → i = k) : (s k).re ≤ 1 / 2 := by
  have hg : HasMatchingGapBound (sourceLabels S) s k 1 1 := by
    rintro w i j ⟨hlt, _, hs, hw, ht⟩ x hx
    have hi := h i j hlt hs
    have hj := h _ _ hw ht
    rw [← hj, Equiv.symm_apply_apply, hj, ← hi, hx, one_mul]
  linarith [H.matching_bound hb zero_le_one hg]

theorem HasDatumPacketEvaluation.common_last_bound (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 1 < b) (h : ∀ i j, i < j → s i - s j = 1 → j = k) : -(1 / 2) ≤ (s k).re := by
  have hg : HasMatchingGapBound (sourceLabels S) s k (-1) 1 := by
    rintro w i j ⟨hlt, _, hs, hw, ht⟩ x hx
    have hi := h i j hlt hs
    have hj := h _ _ hw ht
    rw [← hj, Equiv.symm_apply_apply, hj, ← hi]
    linarith
  linarith [H.matching_bound hb zero_le_one hg]

end Langlands.Global.GeneralLinearResidual
