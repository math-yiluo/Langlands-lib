import Langlands.Analysis.MixedParameterDerivatives
import Langlands.Analysis.ScaledPlaneWaveAction

/-! # The remainder after the leading plane-wave term -/

noncomputable section

open Function Set Filter
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The part of a scaled plane-wave jet beyond its zero-scale term, with one
factor of the scale removed. -/
def scaledPlaneWaveJetRemainder (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ) :
    (k : ℕ) → (Fin k → E) → E → ℂ
  | 0, _ => 0
  | k + 1, v => fun x ↦
      fderiv ℝ (scaledPlaneWaveJet ξ ε u k (Fin.tail v)) x (v 0) +
        Complex.I * (ξ (v 0) : ℂ) * scaledPlaneWaveJetRemainder ξ ε u k (Fin.tail v) x

theorem scaledPlaneWaveJet_eq_zero_add_remainder (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ)
    (k : ℕ) (v : Fin k → E) (x : E) :
    scaledPlaneWaveJet ξ ε u k v x =
      scaledPlaneWaveJet ξ 0 u k v x + (ε : ℂ) * scaledPlaneWaveJetRemainder ξ ε u k v x := by
  induction k with
  | zero => simp [scaledPlaneWaveJet, scaledPlaneWaveJetRemainder]
  | succ k ih =>
    simp only [scaledPlaneWaveJet, scaledPlaneWaveJetRemainder, Complex.ofReal_zero, zero_mul,
      zero_add]
    rw [ih (Fin.tail v)]
    ring

private theorem scaledPlaneWaveJet_zero_off_tsupport (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ)
    (k : ℕ) (v : Fin k → E) (x : E) (hx : x ∉ tsupport u) :
    scaledPlaneWaveJet ξ ε u k v x = 0 ∧ scaledPlaneWaveJetRemainder ξ ε u k v x = 0 := by
  induction k generalizing x with
  | zero => exact ⟨image_eq_zero_of_notMem_tsupport hx, rfl⟩
  | succ k ih =>
    have hvanish : scaledPlaneWaveJet ξ ε u k (Fin.tail v) =ᶠ[𝓝 x] fun _ ↦ 0 := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
      exact (ih (Fin.tail v) y hy).1
    rw [scaledPlaneWaveJet, scaledPlaneWaveJetRemainder]
    simp [hvanish.fderiv_eq, (ih (Fin.tail v) x hx).1, (ih (Fin.tail v) x hx).2]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

private theorem contDiff_directional_snd {u : P × E → ℂ} (hu : ContDiff ℝ ∞ u) (v : E) :
    ContDiff ℝ ∞ (fun q : P × E ↦ fderiv ℝ (fun y ↦ u (q.1, y)) q.2 v) := by
  convert (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := (0, v))) using 1
  funext q
  exact fderiv_snd_slice_apply (hu.differentiable (by simp) q) v

theorem contDiff_scaledPlaneWaveJet_family {ξ : P → E →L[ℝ] ℝ} {ε : P → ℝ}
    {u : P × E → ℂ} (hξ : ContDiff ℝ ∞ ξ) (hε : ContDiff ℝ ∞ ε) (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (v : Fin k → E) :
    ContDiff ℝ ∞
      (fun q : P × E ↦ scaledPlaneWaveJet (ξ q.1) (ε q.1) (fun y ↦ u (q.1, y)) k v q.2) := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    have hφ : ContDiff ℝ ∞ (fun q : P × E ↦ Complex.I * (ξ q.1 (v 0) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((hξ.comp contDiff_fst).clm_apply contDiff_const))
    have h := ih (Fin.tail v)
    exact ((Complex.ofRealCLM.contDiff.comp (hε.comp contDiff_fst)).mul
      (contDiff_directional_snd h (v 0))).add (hφ.mul h)

theorem contDiff_scaledPlaneWaveJetRemainder_family {ξ : P → E →L[ℝ] ℝ} {ε : P → ℝ}
    {u : P × E → ℂ} (hξ : ContDiff ℝ ∞ ξ) (hε : ContDiff ℝ ∞ ε) (hu : ContDiff ℝ ∞ u)
    (k : ℕ) (v : Fin k → E) :
    ContDiff ℝ ∞ (fun q : P × E ↦
      scaledPlaneWaveJetRemainder (ξ q.1) (ε q.1) (fun y ↦ u (q.1, y)) k v q.2) := by
  induction k with
  | zero => exact contDiff_const
  | succ k ih =>
    have hφ : ContDiff ℝ ∞ (fun q : P × E ↦ Complex.I * (ξ q.1 (v 0) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((hξ.comp contDiff_fst).clm_apply contDiff_const))
    have h := contDiff_scaledPlaneWaveJet_family hξ hε hu k (Fin.tail v)
    exact (contDiff_directional_snd h (v 0)).add (hφ.mul (ih (Fin.tail v)))

namespace CoordinateScalarOperator

variable {d r : ℕ} (D : CoordinateScalarOperator E d r)

/-- The first-scale remainder in the plane-wave amplitude action of a
coordinate operator. -/
def scaledPlaneWaveRemainder (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ) (x : E) : ℂ :=
  (∑ k : Fin r, ∑ w : Fin k.val → Fin d, D.coefficient k.castSucc w x *
    (ε : ℂ) ^ (r - k.val - 1) * scaledPlaneWaveJet ξ ε u k.val (D.basis ∘ w) x) +
      ∑ w : Fin r → Fin d, D.coefficient (Fin.last r) w x *
        scaledPlaneWaveJetRemainder ξ ε u r (D.basis ∘ w) x

theorem scaledPlaneWaveAction_eq_symbol_add_remainder (ξ : E →L[ℝ] ℝ) (ε : ℝ)
    (u : E → ℂ) (x : E) :
    D.scaledPlaneWaveAction ξ ε u x =
      Complex.I ^ r * D.principalSymbol x ξ * u x + (ε : ℂ) * D.scaledPlaneWaveRemainder ξ ε u x := by
  rw [← D.scaledPlaneWaveAction_zero ξ u x]
  simp only [scaledPlaneWaveAction, scaledPlaneWaveRemainder, Fin.sum_univ_castSucc,
    Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
  have hlower : (∑ k : Fin r, ∑ w : Fin k.val → Fin d, D.coefficient k.castSucc w x *
      (ε : ℂ) ^ (r - k.val) * scaledPlaneWaveJet ξ ε u k.val (D.basis ∘ w) x) =
      (ε : ℂ) * ∑ k : Fin r, ∑ w : Fin k.val → Fin d, D.coefficient k.castSucc w x *
        (ε : ℂ) ^ (r - k.val - 1) * scaledPlaneWaveJet ξ ε u k.val (D.basis ∘ w) x := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    have hk : r - k.val = (r - k.val - 1) + 1 := by omega
    conv_lhs => rw [hk, pow_succ]
    ring
  have hzero : (∑ k : Fin r, ∑ w : Fin k.val → Fin d, D.coefficient k.castSucc w x *
      (↑(0 : ℝ) : ℂ) ^ (r - k.val) * scaledPlaneWaveJet ξ 0 u k.val (D.basis ∘ w) x) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [Nat.sub_ne_zero_of_lt k.isLt]
  have htop : (∑ w : Fin r → Fin d, D.coefficient (Fin.last r) w x *
      scaledPlaneWaveJet ξ ε u r (D.basis ∘ w) x) =
      (∑ w : Fin r → Fin d, D.coefficient (Fin.last r) w x *
        scaledPlaneWaveJet ξ 0 u r (D.basis ∘ w) x) +
        (ε : ℂ) * ∑ w : Fin r → Fin d, D.coefficient (Fin.last r) w x *
          scaledPlaneWaveJetRemainder ξ ε u r (D.basis ∘ w) x := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [scaledPlaneWaveJet_eq_zero_add_remainder ξ ε]
    ring
  rw [hlower, hzero, htop]
  ring

theorem tsupport_scaledPlaneWaveRemainder_subset (ξ : E →L[ℝ] ℝ) (ε : ℝ) (u : E → ℂ) :
    tsupport (D.scaledPlaneWaveRemainder ξ ε u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport u)
  intro x hx
  by_contra hn
  apply hx
  simp [scaledPlaneWaveRemainder, (scaledPlaneWaveJet_zero_off_tsupport ξ ε u _ _ x hn).1,
    (scaledPlaneWaveJet_zero_off_tsupport ξ ε u _ _ x hn).2]

theorem contDiff_scaledPlaneWaveRemainder_family
    (hD : ∀ k w, ContDiff ℝ ∞ (D.coefficient k w))
    {ξ : P → E →L[ℝ] ℝ} {ε : P → ℝ} {u : P × E → ℂ}
    (hξ : ContDiff ℝ ∞ ξ) (hε : ContDiff ℝ ∞ ε) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞
      (fun q : P × E ↦ D.scaledPlaneWaveRemainder (ξ q.1) (ε q.1) (fun y ↦ u (q.1, y)) q.2) := by
  apply ContDiff.add
  · apply ContDiff.sum
    intro k _
    apply ContDiff.sum
    intro w _
    exact (((hD k.castSucc w).comp contDiff_snd).mul
      ((Complex.ofRealCLM.contDiff.comp (hε.comp contDiff_fst)).pow _)).mul
      (contDiff_scaledPlaneWaveJet_family hξ hε hu k.val (D.basis ∘ w))
  · apply ContDiff.sum
    intro w _
    exact ((hD (Fin.last r) w).comp contDiff_snd).mul
      (contDiff_scaledPlaneWaveJetRemainder_family hξ hε hu r (D.basis ∘ w))

end CoordinateScalarOperator

end Langlands.Analysis
