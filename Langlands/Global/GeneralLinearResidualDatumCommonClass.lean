import Langlands.Global.GeneralLinearResidualDatumLabelSupport
import Langlands.Global.GeneralLinearResidualDatumEqualRanks
import Langlands.Global.GeneralLinearResidualDatumIntervalBound

/-! # A single cuspidal class for an exponential packet evaluation -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour (sourceLabels)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}
local notation "Y" => (Fin b → ℝ)
local notation "Z" => (Fin b → ℂ)

/-- A height displacement constant on the fibres of the given label map. -/
def IsLabelHeight {α : Type*} (L : Fin b → α) (y : Y) : Prop :=
  ∀ i j, L i = L j → y i = y j

namespace DatumGramContour
open private averagedPairing_ray_le from Langlands.Global.GeneralLinearResidualDatumRayBounds
variable [CompactSpace (AdeleQuotient F)] {C : DatumGramContour F a d hd} {hc : C.HasCorootChart} {u : DatumCentreSpace d}
    {L : Fin b → PositiveRankCuspidalClass F} {f : (Fin b → ℝ) → ℂ} {y : Fin b → ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : (Fin b → ℝ) → E} {c : ℂ}

private theorem HasLabelSupport.reverse (H : C.HasLabelSupport hc L φ u)
    (hy : IsLabelHeight L y) (r t : ℝ) :
    C.averagedPairing hc φ f u ((-r) • y) ((-t) • y) =
      C.averagedPairing hc φ f u (t • y) (r • y) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ∀ j, L (C.weylOrder hc i j) = L j
  · have hfix (j) : y (C.weylOrder hc i j) = y j := hy _ _ (h j)
    have he (z : Z) (a : ℝ) :
        heightShiftCharacter (a • y) (z ∘ C.weylOrder hc i) = heightShiftCharacter (a • y) z := by
      rw [heightShiftCharacter_ray, heightShiftCharacter_ray]
      have hs := Equiv.sum_comp (C.weylOrder hc i) (fun j => z j * y j)
      simp only [hfix] at hs
      rw [show (∑ j, (z ∘ C.weylOrder hc i) j * (y j : ℂ)) = _ from hs]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [weylHeightTest, ← neg_smul, neg_neg, he]
    rw [mul_comm (heightShiftCharacter ((-r) • y) _)]
  · simp only [H i (not_forall.mp h) f, zero_mul]

private theorem HasLabelSupport.decay (H : C.HasLabelSupport hc L φ u)
    (hy : IsLabelHeight L y) (ha : 0 < heightRaySlope u.val y)
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z) :
    HasDecayingGramRay (fun t : ℝ => v (t • y)) := by
  let B (i : Fin C.l) := ∫ x, ‖C.averagedKernel φ f u i x‖ ∂Measure.addHaar
  let A := heightRaySlope u.val y
  let T (i : Fin C.l) := heightRaySlope (u.val ∘ C.weylOrder hc i) y
  refine HasDecayingGramRay.of_bound (B := ‖c‖ * ∑ i, B i) ha ?_ ?_
  · intro t _
    rw [he, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (averagedPairing_ray_le C hc φ f u y t t).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    change B i * (Real.exp (-(t * A)) * Real.exp (t * T i)) = B i
    by_cases h : ∀ j, L (C.weylOrder hc i j) = L j
    · have hfix (j) : y (C.weylOrder hc i j) = y j := hy _ _ (h j)
      have hA : T i = A := by
        have hs := Equiv.sum_comp (C.weylOrder hc i) (fun j => u.val j * y j)
        simp only [hfix] at hs
        exact hs
      rw [hA, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · have hB : B i = 0 := by simp only [B, H i (not_forall.mp h) f, norm_zero, integral_zero]
      rw [hB, zero_mul]
  · intro r
    refine ⟨‖c‖ * ∑ i, B i * Real.exp (r * T i), fun t => ?_⟩
    rw [he, norm_mul, mul_assoc, Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    refine (averagedPairing_ray_le C hc φ f u y t r).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    change B i * (Real.exp (-(t * A)) * Real.exp (r * T i)) = _
    rw [mul_comm (Real.exp (-(t * A))), ← mul_assoc]

/-- Every direction constant on the cuspidal classes annihilates the real centre
if a fixed Hilbert vector evaluates the translated packet by an exponential. -/
theorem HasLabelSupport.slope_eq_zero [CompleteSpace E] (H : C.HasLabelSupport hc L φ u)
    (he : ∀ y z, ⟪v y, v z⟫_ℂ = c * C.averagedPairing hc φ f u y z)
    (w : E) (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s) (hy : IsLabelHeight L y) :
    heightRaySlope u.val y = 0 := by
  have hn (z : Y) (hz : IsLabelHeight L z) : ¬ 0 < heightRaySlope u.val z := by
    intro ha
    apply (H.decay hz ha he).not_exponential _ w (∑ j, s j * z j)
    · exact fun t => (hp _).trans (heightShiftCharacter_ray s z t)
    · intro r t
      rw [he, he, H.reverse hz]
  have hm := not_lt.mp (hn (-y) (fun i j hij => congrArg Neg.neg (hy i j hij)))
  simp only [heightRaySlope, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_nonpos] at hm
  exact le_antisymm (not_lt.mp (hn y hy)) hm

end DatumGramContour

private theorem slope_eq_zero_of_separated {A : ℝ} (hb : 0 < b) {y : Y}
    (h : ∀ u : DatumCentreSpace d, (∀ i j, i < j → A < u.val i - u.val j) → heightRaySlope u.val y = 0)
    (v : DatumCentreSpace d) : heightRaySlope v.val y = 0 := by
  obtain ⟨X, hX⟩ := (datumSingletonChart d hb).exists_orderedPath (A + 2 * ‖v.val‖) 1 one_pos
  let u : DatumCentreSpace d := X (b - 1)
  have hu (i j : Fin b) (hij : i < j) : A + 2 * ‖v.val‖ < u.val i - u.val j :=
    (hX.1.1 (b - 1)).1.1 i j hij (by change i.val < b - 1; omega)
  have hz := h u (fun i j hij => by linarith [hu i j hij, norm_nonneg v.val])
  have hh := h (u + v) (fun i j hij => by
    change A < u.val i + v.val i - (u.val j + v.val j)
    have hi := abs_le.mp (show |v.val i| ≤ ‖v.val‖ from norm_le_pi_norm v.val i)
    have hj := abs_le.mp (show |v.val j| ≤ ‖v.val‖ from norm_le_pi_norm v.val j)
    linarith [hu i j hij])
  change (∑ j, (u.val j + v.val j) * y j) = 0 at hh
  simp only [add_mul, Finset.sum_add_distrib] at hh
  unfold heightRaySlope at hz
  rwa [hz, zero_add] at hh

variable [CompactSpace (AdeleQuotient F)] {S : ∀ i, CuspidalOperatorRealization F (d i)}

theorem HasDatumPacketEvaluation.label_slope_eq_zero (H : HasDatumPacketEvaluation d hd S φ s)
    (hb : 0 < b) {y : Y} (hy : IsLabelHeight (sourceLabels S) y) (v : DatumCentreSpace d) :
    heightRaySlope v.val y = 0 := by
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨A, hA⟩ := C.exists_gap_regularAt R
  obtain ⟨B, hB⟩ := C.exists_labelSupport hc hb hS hφ
  refine slope_eq_zero_of_separated (A := max A B) hb (fun u hu => ?_) v
  obtain ⟨hr, hi⟩ := hR u (hA u (fun i j hij => (le_max_left A B).trans_lt (hu i j hij)))
  have hgram := he u hr hf hs
  rw [C.initialPairing_eq_averagedPairing hc (hi hf hs)] at hgram
  exact (hB u (fun i j hij => (le_max_right A B).trans_lt (hu i j hij))).slope_eq_zero hgram w hp hy

/-- A fixed-vector exponential evaluation forces a single inducing class,
without any regularity, ordering or size hypothesis on its exponent. -/
theorem HasDatumPacketEvaluation.common (H : HasDatumPacketEvaluation d hd S φ s) :
    HasCommonDatumClass F S := by
  classical
  intro i j
  change sourceLabels S i = sourceLabels S j
  by_contra hn
  let y : Y := fun k => if sourceLabels S k = sourceLabels S i then 1 else 0
  have hy : IsLabelHeight (sourceLabels S) y := by
    intro l m hlm
    simp only [y, hlm]
  let v : Y := fun k => (if k = i then ((d j + 1 : ℕ) : ℝ) else 0) -
    (if k = j then ((d i + 1 : ℕ) : ℝ) else 0)
  have hv : v ∈ DatumCentreSpace d := by
    rw [LinearMap.mem_ker, intervalCentreForm_apply]
    simp only [v, one_mul, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, sub_self]
  have h := H.label_slope_eq_zero (Nat.zero_le i.val |>.trans_lt i.isLt) hy ⟨v, hv⟩
  simp only [heightRaySlope, v, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, y, ite_eq_right (Ne.symm hn), mul_one, mul_zero, sub_zero] at h
  exact (show (0 : ℝ) < ((d j + 1 : ℕ) : ℝ) by positivity).ne' h

end Langlands.Global.GeneralLinearResidual
