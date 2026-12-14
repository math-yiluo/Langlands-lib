import Langlands.Global.GeneralLinearResidualIntervalPacketMoments

/-! # The two-block Satake family in Fourier coordinates -/

noncomputable section

set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Langlands.Unramified

namespace Langlands.Global.GeneralLinearResidual

variable (r t : ℕ)

/-- Ranks of the ordered pair of blocks. -/
def twoBlockRanks (i : Fin 2) : ℕ := if i = 0 then r + 1 else t + 1

theorem twoBlockRanks_pos (i : Fin 2) : 0 < twoBlockRanks r t i := by
  unfold twoBlockRanks
  split <;> omega

theorem twoBlockRanks_sum : ∑ i, 1 * twoBlockRanks r t i = (r + t + 1) + 1 := by
  simp [Fin.sum_univ_two, twoBlockRanks]
  omega

/-- The centred direction in which the first exponent minus the second is one. -/
def twoBlockDirection (i : Fin 2) : ℝ :=
  if i = 0 then (t + 1 : ℝ) / (r + t + 2 : ℝ) else -((r + 1 : ℝ) / (r + t + 2 : ℝ))

private theorem direction_mem : twoBlockDirection r t ∈
    IntervalCentreSpace (fun _ => 1) (twoBlockRanks r t) := by
  rw [LinearMap.mem_ker, intervalCentreForm_apply, Fin.sum_univ_two]
  simp [twoBlockRanks, twoBlockDirection]
  ring

private def centreLine : (Fin 1 → ℝ) →ₗ[ℝ] IntervalCentreSpace (fun _ => 1) (twoBlockRanks r t) :=
  ((2 * Real.pi) • (LinearMap.proj (0 : Fin 1) : (Fin 1 → ℝ) →ₗ[ℝ] ℝ)).smulRight
    ⟨twoBlockDirection r t, direction_mem r t⟩

private theorem centreLine_injective : Function.Injective (centreLine r t) := by
  intro x y he
  have h := congrArg (fun z : IntervalCentreSpace (fun _ => 1) (twoBlockRanks r t) => z.val 0) he
  change 2 * Real.pi * x 0 * twoBlockDirection r t 0 =
    2 * Real.pi * y 0 * twoBlockDirection r t 0 at h
  have hd : 0 < twoBlockDirection r t 0 := by
    simp only [twoBlockDirection, ite_true]
    positivity
  funext i
  rw [Subsingleton.elim i 0]
  exact mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) (mul_right_cancel₀ hd.ne' h)

/-- The imaginary axis in the Gram integral parametrizes the entire
relative centre. Fourier frequency `x 0` gives exponent difference `2π x 0`. -/
def twoBlockCentreEquiv : (Fin 1 → ℝ) ≃L[ℝ] IntervalCentreSpace (fun _ => 1) (twoBlockRanks r t) :=
  let hdim : Module.finrank ℝ (Fin 1 → ℝ) =
      Module.finrank ℝ (IntervalCentreSpace (fun _ => 1) (twoBlockRanks r t)) := by
    rw [finrank_intervalCentreSpace _ _ (by decide) (fun _ => by decide) (twoBlockRanks_pos r t)]
    simp
  (LinearEquiv.ofBijective (centreLine r t) ⟨centreLine_injective r t,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (centreLine_injective r t)⟩).toContinuousLinearEquiv

theorem twoBlockCentreEquiv_apply (x : Fin 1 → ℝ) (i : Fin 2) :
    (twoBlockCentreEquiv r t x).val i = 2 * Real.pi * x 0 * twoBlockDirection r t i := rfl

variable (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)

/-- Translate each block by its centred power of the norm at a complex
parameter `z`. This includes the imaginary line and the possible pole `1`. -/
def twoBlockLineEigenvalues (z : ℂ) : Eigenvalues ((r + t + 1) + 1) := by
  let phase (i : Fin 2) := Complex.exp (-(Real.log q : ℂ) * (z * twoBlockDirection r t i))
  refine ⟨(Finset.univ : Finset (Σ i, Fin (1 * twoBlockRanks r t i))).val.map (fun j =>
    a j.1 j.2 * Units.mk0 (phase j.1) (Complex.exp_ne_zero _)), ?_⟩
  simpa only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_sigma,
    Fintype.card_fin] using twoBlockRanks_sum r t

theorem twoBlockLineEigenvalues_imaginary (x : Fin 1 → ℝ) :
    twoBlockLineEigenvalues r t a q (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) =
      intervalEigenvalues (fun _ => 1) (twoBlockRanks r t) (twoBlockRanks_sum r t)
        a q (twoBlockCentreEquiv r t x) := by
  apply Subtype.ext
  have hh (i : Fin 2) : -(Real.log q : ℂ) *
      ((((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) * twoBlockDirection r t i) =
      ((-Real.log q * (twoBlockCentreEquiv r t x).val i : ℝ) : ℂ) * Complex.I := by
    rw [twoBlockCentreEquiv_apply]
    push_cast
    ring
  simp only [twoBlockLineEigenvalues, intervalEigenvalues, hh]

/-- A fixed Satake multiset occurs on a null set of Fourier frequencies. -/
theorem ae_twoBlockLineEigenvalues_ne (hq : 1 < q) (A : Eigenvalues ((r + t + 1) + 1)) :
    ∀ᵐ x : Fin 1 → ℝ, twoBlockLineEigenvalues r t a q
      (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) ≠ A := by
  let e := twoBlockCentreEquiv r t
  let μ := Measure.map e volume
  let : IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  have he : QuasiMeasurePreserving e volume μ := ⟨e.continuous.measurable, Measure.AbsolutelyContinuous.rfl⟩
  filter_upwards [he.ae (ae_intervalEigenvalues_ne (fun _ => 1) (twoBlockRanks r t)
    (twoBlockRanks_sum r t) (by decide) (fun _ => by decide) (twoBlockRanks_pos r t) a hq μ A)]
    with x hx
  rw [twoBlockLineEigenvalues_imaginary]
  exact hx

theorem eulerCoefficientBound_twoBlockLineEigenvalues (x : Fin 1 → ℝ) :
    eulerCoefficientBound (twoBlockLineEigenvalues r t a q
      (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I)) =
      ∏ j : Σ i, Fin (1 * twoBlockRanks r t i), (1 + ‖(a j.1 j.2 : ℂ)‖) := by
  rw [twoBlockLineEigenvalues_imaginary, eulerCoefficientBound_intervalEigenvalues]

open scoped InnerProductSpace
open Langlands.Analysis

/-- The same complex Hecke scalar difference is evaluated on the Fourier
axis and at the possible pole. -/
def twoBlockHeckeDifference {p : ℕ} [Fact p.Prime] (K : PadicField p)
    (A : Eigenvalues ((r + t + 1) + 1)) (i : Fin ((r + t + 1) + 2)) (z : ℂ) : ℂ :=
  standardHeckeScalar K (twoBlockLineEigenvalues r t a q z) i - standardHeckeScalar K A i

local notation "J" => Fin ((r + t + 1) + 2)

/-- Detection for a Gram expansion in the one-dimensional Fourier coordinate.
The conclusion identifies the local multiset at the potential pole. -/
theorem satake_eq_of_twoBlockPacket_sum {p : ℕ} [Fact p.Prime] (K : PadicField p)
    {W E : Type*} [Fintype W] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hq : 1 < q) {A : Eigenvalues ((r + t + 1) + 1)} {v : List J → E}
    {Y : List J → W → (Fin 1 → ℝ) → ℂ} {c : List J → ℂ}
    {T S : J → Module.End ℂ E}
    (hY : ∀ l w, Integrable (Y l w))
    (hgram : ∀ l, ⟪v l, v l⟫_ℂ = (∑ w, ∫ z, Y l w z) + c l)
    (hstep : ∀ i l w, ∀ᵐ x, Y (i :: l) w x =
      ((‖twoBlockHeckeDifference r t a q K A i
        (((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) * Y l w x)
    (hc : ∀ i l, c (i :: l) =
      ((‖twoBlockHeckeDifference r t a q K A i 1‖ ^ 2 : ℝ) : ℂ) * c l)
    (hv : ∀ i l, v (i :: l) = T i (v l) - standardHeckeScalar K A i • v l)
    (hadj : ∀ i x y, ⟪x, S i y⟫_ℂ = ⟪T i x, y⟫_ℂ)
    (hTT : ∀ i j, Commute (T i) (T j)) (hTS : ∀ i j, Commute (T i) (S j))
    {x : E} (hx : ∀ i, T i x = standardHeckeScalar K A i • x) (hne : ⟪x, v []⟫_ℂ ≠ 0) :
    c [] ≠ 0 ∧ twoBlockLineEigenvalues r t a q 1 = A := by
  refine satake_eq_of_packet_moments K (b := fun z : Fin 1 → ℝ =>
    twoBlockLineEigenvalues r t a q (((2 * Real.pi * z 0 : ℝ) : ℂ) * Complex.I))
    (g := fun z => ∑ w, Y [] w z) ?_ hv hadj hTT hTS
    (Filter.Eventually.of_forall fun z => (eulerCoefficientBound_twoBlockLineEigenvalues
      r t a q z).le) (ae_twoBlockLineEigenvalues_ne r t a q hq A) hx hne
  exact scalarPacketMoments_of_sum hY hgram hstep hc

end Langlands.Global.GeneralLinearResidual
