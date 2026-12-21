import Langlands.Global.GeneralLinearResidualDatumWallProfile

/-! # Strict endpoint bounds from a translated Gram kernel -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry Set Filter
open scoped InnerProductSpace ComplexConjugate Classical Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.Analysis Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {s : Fin b → ℂ} {k : Fin b} {p : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

/-- A bounded first argument along the signed ray, for each fixed second argument. -/
def gramFirstBounded (k : Fin b) (p : ℝ) : Submodule ℂ K where
  carrier := {G | ∀ z, ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ‖G (heightStep k (-p * t)) z‖ ≤ M}
  zero_mem' := fun _ => ⟨0, fun _ _ => by simp⟩
  add_mem' := by
    intro G H hG hH z
    obtain ⟨M, hM⟩ := hG z
    obtain ⟨N, hN⟩ := hH z
    exact ⟨M + N, fun t ht => (norm_add_le _ _).trans (add_le_add (hM t ht) (hN t ht))⟩
  smul_mem' := by
    intro c G hG z
    obtain ⟨M, hM⟩ := hG z
    refine ⟨‖c‖ * M, fun t ht => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (hM t ht) (norm_nonneg _)

/-- The two bounds used for a single-wall contour. -/
def gramWallBound (k : Fin b) (p : ℝ) := gramGrowth k p 1 ⊓ gramFirstBounded k p

theorem gramWallBound_translate (G : K) (h : G ∈ gramWallBound k p) (u : Y) :
    (fun y z => G y (z + u)) ∈ gramWallBound k p := by
  refine ⟨?_, fun z => h.2 (z + u)⟩
  change (fun y z => G y (z + u)) ∈ gramGrowth k p 1
  simpa only [add_zero] using gramGrowth_translate h.1 0 u

theorem strict_of_gramWallBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {v : (Fin b → ℝ) → E} (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) ∈ gramWallBound k p) : p * (s k).re < 1 / 2 := by
  let y := fun t : ℝ => heightStep k (-p * |t|)
  let c := fun t : ℝ => (Real.exp (-(|t| * (1 / 2))) : ℂ)
  let V := fun t : ℝ => c t • v (y t)
  have hn (t) : ‖c t‖ = Real.exp (-(|t| * (1 / 2))) := by
    unfold c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have he (t r) : ‖⟪V t, V r⟫_ℂ‖ = ‖c t‖ * (‖c r‖ * ‖⟪v (y t), v (y r)⟫_ℂ‖) := by
    simp only [V, inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj]
    exact mul_left_comm _ _ _
  obtain ⟨M, _, hM⟩ := mem_gramGrowth.mp hG.1 0 0
  have hd : HasDecayingGramRay V := by
    apply HasDecayingGramRay.of_bound (A := 1 / 2) (B := M) (by norm_num)
    · intro t _
      have ht := hM |t| (abs_nonneg _)
      simp only [zero_add, one_mul] at ht
      rw [he, hn]
      apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
        (Real.exp_pos _).le) (Real.exp_pos _).le)
      rw [← mul_assoc, ← Real.exp_add, mul_left_comm _ M, ← Real.exp_add,
        show -(|t| * (1 / 2)) + -(|t| * (1 / 2)) + |t| = 0 by ring, Real.exp_zero, mul_one]
    · intro r
      obtain ⟨N, hN⟩ := hG.2 (y r)
      have h₀ := (norm_nonneg _).trans (hN 0 le_rfl)
      refine ⟨‖c r‖ * N, fun t => ?_⟩
      rw [he, hn t, mul_comm (‖c r‖ * N)]
      exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [le_abs_self t]))
        (mul_le_mul_of_nonneg_left (hN |t| (abs_nonneg _)) (norm_nonneg _))
        (by positivity) (Real.exp_pos _).le
  obtain ⟨t, ht, ht₀⟩ := ((Metric.tendsto_nhds.mp (hd.weak w) 1 one_pos).and
    (eventually_gt_atTop (0 : ℝ))).exists
  unfold V at ht
  rw [dist_zero_right, inner_smul_right, norm_mul, hn, hp,
    show y t = heightStep k (-p * |t|) from rfl, norm_heightShiftCharacter_heightStep, ← Real.exp_add,
    Real.exp_lt_one_iff, abs_of_pos ht₀] at ht
  apply lt_of_mul_lt_mul_right _ ht₀.le
  linarith

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {C : DatumGramContour F a d hd} {g : Fin C.l → (Fin b → ℂ) → ℂ} {f : (Fin b → ℝ) → ℂ}

theorem groupedEntry_wallBound (hc : C.HasCorootChart) {B : HeightIntervalChart b} {x : B.Centre}
    (hB : B.MatchesRanks d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f)
    (hg : ∀ i, IsPolynomiallyBoundedCoefficient (fun v => g i (B.planeParameter x v)))
    (hn : p * B.realSlots x k ≤ 0) (h : ∀ i, p * (B.realSlots x k - B.realSlots x i) ≤ 1) :
    B.groupedEntry x (C.blockSum hc f g) ∈ gramWallBound k p := by
  refine ⟨groupedEntry_growth hc hB hf hs hg (fun i => h _), ?_⟩
  intro z
  let g₀ := fun v => C.blockSum hc f g 0 z (B.planeParameter x v)
  refine ⟨∫ v, ‖g₀ v‖, fun t ht => ?_⟩
  rw [HeightIntervalChart.groupedEntry, groupedPlanePairing, Complex.norm_conj]
  apply (norm_integral_le_integral_norm _).trans
  have he (v) : ‖C.blockSum hc f g (heightStep k (-p * t)) z (B.planeParameter x v)‖ =
      ‖g₀ v‖ * Real.exp (p * B.realSlots x k * t) := by
    have he' (u : Fin b → ℂ) : C.blockSum hc f g (heightStep k (-p * t)) z u =
        C.blockSum hc f g 0 z u * heightShiftCharacter (heightStep k (-p * t)) u := by
      unfold blockSum
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      simp only [weylHeightTest, heightShiftCharacter, Pi.zero_apply, Complex.ofReal_zero,
        mul_zero, Finset.sum_const_zero, neg_zero, Complex.exp_zero, one_mul]
      ring
    rw [he', norm_mul, norm_heightShiftCharacter_heightStep, B.planeParameter_re_realSlots,
      show -B.realSlots x k * (-p * t) = p * B.realSlots x k * t by ring]
  simp only [he, integral_mul_const]
  exact mul_le_of_le_one_right (integral_nonneg (fun _ => norm_nonneg _))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn ht))

end DatumGramContour
open DatumGramContour

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    {a : ℕ} {d : Fin b → ℕ} {hd : ∑ i, (d i + 1) = a + 1}
    {S : ∀ i, CuspidalOperatorRealization F (d i)} {φ : AdelicGL F (a + 1) → ℂ}

/-- A sole matched pair forces equality at both ends of the step bound. -/
theorem HasDatumPacketEvaluation.sole_pair_endpoint (H : HasDatumPacketEvaluation d hd S φ s)
    {j h : Fin b} (hp : matchedUnitPairs (sourceLabels S) s = {(j,h)})
    (he : IsInteriorWallEnd j h k p) : p * (s k).re = 1 / 2 := by
  have hmem : (j,h) ∈ matchedUnitPairs (sourceLabels S) s := hp.symm ▸ Finset.mem_singleton_self _
  obtain ⟨hj, _, hs⟩ := mem_matchedUnitPairs.mp hmem
  change j < h at hj
  have hsub : (s j).re - (s h).re = 1 := congrArg Complex.re hs
  let x : Fin b → ℝ := fun i => if i ≤ j then 1 else 0
  have hx : IsMatchedGapProfile (sourceLabels S) s x := by
    constructor
    · intro i l hil
      unfold x
      split_ifs <;> first | omega | norm_num
    · intro i l hil hL hs
      have hi : (i,l) ∈ matchedUnitPairs (sourceLabels S) s :=
        mem_matchedUnitPairs.mpr ⟨hil, hL, hs⟩
      rw [hp, Finset.mem_singleton] at hi
      cases hi
      simp [x, hj.not_ge]
  have h₁ := H.matched_bound hx j 1 1 (fun i => by unfold x; split_ifs <;> norm_num)
  have h₂ := H.matched_bound hx h (-1) 1 (fun i => by unfold x; split_ifs <;> norm_num)
  rcases he with ⟨hk, rfl, _⟩ | ⟨hk, rfl, _⟩ <;> rw [hk] <;> linarith

end Langlands.Global.GeneralLinearResidual
