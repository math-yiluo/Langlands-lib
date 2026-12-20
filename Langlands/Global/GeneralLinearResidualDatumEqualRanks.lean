import Langlands.Global.GeneralLinearResidualDatumRayBounds

/-! # Equal ranks forced by an exponential packet evaluation -/
noncomputable section
open MeasureTheory NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints Langlands.Analysis
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {b : ℕ} {d : Fin b → ℕ}

/-- Vanishing on all separated centres implies vanishing on the whole
weighted hyperplane, by taking a difference of two separated centres. -/
theorem sum_eq_zero_of_separated {A : ℝ} (hb : 0 < b)
    (h : ∀ u : DatumCentreSpace d, (∀ i j, i < j → A < u.val i - u.val j) → ∑ j, u.val j = 0)
    (v : DatumCentreSpace d) : ∑ j, v.val j = 0 := by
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
  change (∑ j, (u.val j + v.val j)) = 0 at hh
  rwa [Finset.sum_add_distrib, hz, zero_add] at hh

theorem ranks_eq_of_centre_sum_eq_zero (h : ∀ u : DatumCentreSpace d, ∑ j, u.val j = 0)
    (i j : Fin b) : d i = d j := by
  let v : Fin b → ℝ := fun k => (if k = i then ((d j + 1 : ℕ) : ℝ) else 0) -
    (if k = j then ((d i + 1 : ℕ) : ℝ) else 0)
  have hv : v ∈ DatumCentreSpace d := by
    rw [LinearMap.mem_ker, intervalCentreForm_apply]
    simp only [v, one_mul, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm, sub_self]
  have he := h ⟨v, hv⟩
  simp only [v, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_eq_zero] at he
  exact Nat.add_right_cancel (Nat.cast_injective (R := ℝ) he.symm)

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {a : ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} {S : ∀ i, CuspidalOperatorRealization F (d i)}
    {φ : AdelicGL F (a + 1) → ℂ} {s : Fin b → ℂ}
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "E" => Lp ℂ 2 (normOneRationalQuotientHaarMeasure F G)
local notation "Y" => (Fin b → ℝ)

/-- One smooth compactly supported profile and one fixed Hilbert vector
realizing the exponential on every translate of the projected datum packet. -/
def HasDatumPacketEvaluation (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (φ : AdelicGL F (a + 1) → ℂ) (s : Fin b → ℂ) : Prop :=
  ∃ (hS : ∀ i, IsTrivialOnSplitCentre (S i)) (hφ : IsCuspidalDatumSection d hd S φ)
    (f : Y → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (w : E),
    ∀ y, ⟪w, projectedDatumPacket F a d hd hS hφ hf hs y⟫_ℂ = heightShiftCharacter y s

theorem HasDatumPacketEvaluation.planes (H : HasDatumPacketEvaluation d hd S φ s) :
    ∃ (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) (A : ℝ),
      ∀ u : DatumCentreSpace d, (∀ i j, i < j → A < u.val i - u.val j) →
        (∑ j, u.val j = 0) ∧ ∀ y, C.IsDecayDirection hc u y →
          0 < heightRaySlope (fun j => (s j).re) y := by
  obtain ⟨hS, hφ, f, hf, hs, w, hp⟩ := H
  obtain ⟨C, hc, c, _, he⟩ := exists_initialPairing F a d hd hS hφ
  obtain ⟨R, hR⟩ := C.exists_integrableInitialKernel hS hφ
  obtain ⟨A, hA⟩ := C.exists_gap_regularAt R
  refine ⟨C, hc, A, fun u hu => ?_⟩
  obtain ⟨hr, hi⟩ := hR u (hA u hu)
  have hgram := he u hr hf hs
  rw [C.initialPairing_eq_averagedPairing hc (hi hf hs)] at hgram
  exact ⟨DatumGramContour.sum_eq_zero_of_exponential hgram w hp,
    fun _ hy => hy.positive hgram w hp⟩

theorem HasDatumPacketEvaluation.equalRanks (H : HasDatumPacketEvaluation d hd S φ s)
    (i j : Fin b) : d i = d j := by
  obtain ⟨C, hc, A, h⟩ := H.planes
  exact ranks_eq_of_centre_sum_eq_zero
    (sum_eq_zero_of_separated (A := A) (Nat.zero_le i.val |>.trans_lt i.isLt) (fun u hu => (h u hu).1)) i j

end Langlands.Global.GeneralLinearResidual
