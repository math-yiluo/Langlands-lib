import Langlands.Global.PhaseFourierInversion

/-! # Fourier invariance for a family of quadratic phases -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Global.WeilSiegel

variable {X I : Type*} [AddCommGroup X] [MeasurableSpace X] (μ : Measure X)
    (b : X → X → Circle) (Γ : AddSubgroup X) [Countable Γ] {s : Set X}

/-- The lattice summation identity for arbitrary translates of arbitrary modulations. -/
def HasPhasePoisson (f : X → ℂ) : Prop :=
  ∀ x y : X, let g := fun z => phaseModulation b f y (z - x)
    (∑' γ : Γ, phaseFourier μ b g γ) = ∑' γ : Γ, g γ

/-- The evaluation and integral terms together with the nonzero phase terms.
The inverse phase uses the negative sign for the frequency variable. -/
def quadraticPhaseSeries (q : I → X → Circle) (f : X → ℂ) : ℂ :=
  f 0 + (∫ x, f x ∂μ) + ∑' i, ∫ x, f x * (((q i x)⁻¹ : Circle) : ℂ) ∂μ

variable [MeasurableAdd X] [μ.IsAddLeftInvariant] [MeasurableNeg X] [μ.IsNegInvariant]
    (hb : ∀ x y z, b x (y + z) = b x y * b x z)
    (hb' : ∀ x y z, b (x + y) z = b x z * b y z)
    (hs : IsAddFundamentalDomain Γ s μ) (f : X → ℂ)
    (hf : Integrable f μ) (hF : Integrable (phaseFourier μ b f) μ)
    (hp : HasPhasePoisson μ b Γ f)

include hb hb' hs hf hF hp in
/-- Change from the fixed Fourier pairing to the polarization of a given phase. -/
theorem integral_phaseFourier_inversePhase (q q' : X → Circle) (T : X ≃ᵐ X)
    (hT : MeasurePreserving T μ μ) (hadd : ∀ x y, T (x + y) = T x + T y)
    (E : Γ ≃ Γ) (hE : ∀ γ : Γ, T γ = E γ)
    (hqm : Measurable fun x => (q x : ℂ)) (hqΓ : ∀ γ : Γ, q γ = 1)
    (hq : ∀ x y, q (x + y) = q x * q y * b x (T y))
    (hq' : ∀ x, q' (T x) = (q x)⁻¹) :
    (∫ x, phaseFourier μ b f x * (((q' x)⁻¹ : Circle) : ℂ) ∂μ) =
      ∫ x, f x * (((q x)⁻¹ : Circle) : ℂ) ∂μ := by
  let B := fun x y => b x (T y)
  have hB : ∀ x y z, B x (y + z) = B x y * B x z := by simp only [B, hadd, hb, implies_true]
  have hB' : ∀ x y z, B (x + y) z = B x z * B y z := fun x y z => hb' x y (T z)
  have hFT : Integrable (phaseFourier μ B f) μ := hT.integrable_comp_of_integrable hF
  rw [← hT.integral_comp' (fun x => phaseFourier μ b f x * (((q' x)⁻¹ : Circle) : ℂ))]
  simp_rw [hq', inv_inv]
  refine integral_quadraticPhase_fourier μ B q hB hB' Γ hq hqΓ hs hqm f hf hFT ?_
  intro y
  let g := phaseTranslate B f y
  calc
    _ = ∑' γ : Γ, phaseFourier μ b g (E γ) := by
      refine tsum_congr fun γ => ?_
      change phaseFourier μ b g (T γ) = _
      rw [hE]
    _ = _ := (E.tsum_eq (fun γ : Γ => phaseFourier μ b g γ)).trans (hp y (T y))

include hb hb' hs hf hF hp in
/-- Fourier transformation swaps evaluation with integration and permutes
the inverse phase terms. -/
theorem quadraticPhaseSeries_fourier (hvol : μ s = 1)
    (hΓ : ∀ γ δ : Γ, b γ δ = 1) (hsep : ∀ γ : Γ, γ ≠ 0 → ∃ x, b γ x ≠ 1)
    (hbm : ∀ γ : Γ, Measurable fun y => (b γ y : ℂ)) (hsum : Summable fun γ : Γ => ‖f γ‖)
    (q : I → X → Circle) (e : I ≃ I)
    (hqm : ∀ i, Measurable fun x => (q i x : ℂ)) (hqΓ : ∀ i, ∀ γ : Γ, q i γ = 1)
    (hchange : ∀ i, ∃ T : X ≃ᵐ X, MeasurePreserving T μ μ ∧ (∀ x y, T (x + y) = T x + T y) ∧
      (∃ E : Γ ≃ Γ, ∀ γ : Γ, T γ = E γ) ∧
      (∀ x y, q i (x + y) = q i x * q i y * b x (T y)) ∧ ∀ x, q (e i) (T x) = (q i x)⁻¹) :
    quadraticPhaseSeries μ q (phaseFourier μ b f) = quadraticPhaseSeries μ q f := by
  have h0 (x : X) : b x 0 = 1 := by
    have h := hb x 0 0
    rw [zero_add] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  have heval : phaseFourier μ b f 0 = ∫ x, f x ∂μ := by simp [phaseFourier, h0]
  have hint := integral_phaseFourier_eq_zero_eval μ b Γ hb hb' hΓ hsep hs hvol hbm f hF hsum
    (fun y => by simpa only [sub_zero] using hp 0 y)
  unfold quadraticPhaseSeries
  rw [heval, hint, add_comm _ (f 0)]
  congr 1
  refine (e.tsum_eq _).symm.trans (tsum_congr fun i => ?_)
  obtain ⟨T, hT, hadd, ⟨E, hE⟩, hq, hq'⟩ := hchange i
  exact integral_phaseFourier_inversePhase μ b Γ hb hb' hs f hf hF hp (q i) (q (e i)) T hT hadd
    E hE (hqm i) (hqΓ i) hq hq'

end Langlands.Global.WeilSiegel
