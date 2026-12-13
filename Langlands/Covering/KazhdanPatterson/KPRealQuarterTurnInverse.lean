import Langlands.Covering.KazhdanPatterson.KPRealCotangentContinuationPair
import Langlands.Covering.KazhdanPatterson.KPSelectedLocalContinuation

/-! # Inverting a normalized quarter turn by real root coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Real _root_.Topology

variable {n r : ℕ} {i j : Fin r} {E : Type*} [Group E]

local notation "V" => (Fin r → ℂ)
local notation "gap" => (fun ν : V => (n : ℂ) * (ν i - ν j))
local notation "turn" => (fun (b : E) (x : ℝ → E) (F : V → E → ℂ) (ν : V) (y : E) (t : ℝ) =>
  F ν (b * x t * y))

private theorem affine_integral {f : ℝ → ℂ} (hf : Measurable f) (hi : Integrable f)
    (b : ℂ) (s α : ℝ) (hα : α ≠ 0) :
    Measurable (fun t => b * f (s + α * t)) ∧ Integrable (fun t => b * f (s + α * t)) ∧
      (∫ t, b * f (s + α * t)) = b * ((|α|⁻¹ : ℝ) : ℂ) * ∫ t, f t := by
  refine ⟨measurable_const.mul (hf.comp (by fun_prop)),
    ((hi.comp_add_left s).comp_mul_left' hα).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun t => f (s + t)) α,
    integral_add_left_eq_self, Complex.real_smul, abs_inv, mul_assoc]

private theorem turn_amplitude {k x a : ℝ → E} {w : E} {δ : ℝ}
    (hchart : ∀ θ ∈ Ioo 0 π, w * x (cotan θ) =
      x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + δ)))
    (F : E → ℂ) (u : ℂ) (hU : ∀ t y, F (x t * y) = F y)
    (hA : ∀ (t : ℝ) y, F (a t * y) = Complex.exp ((u + 1) * (t : ℂ)) * F y)
    (y : E) : HasCotangentAmplitude (fun t => F (w * x t * y)) (fun θ => F (k (θ + δ) * y)) u := by
  intro θ hθ
  have hs := sin_pos_of_mem_Ioo hθ
  dsimp only
  rw [hchart θ hθ, mul_assoc (x _), hU, mul_assoc (a _), hA, smul_eq_mul,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne'), Complex.ofReal_log hs.le,
    mul_comm (Complex.log (Real.sin θ : ℂ))]

/-- The two root transformation laws used in the cotangent chart. -/
def KPRealRootLaws (n : ℕ) (i j : Fin r) (d : RealCharacterData) (x a : ℝ → E)
    (F : V → E → ℂ) : Prop :=
  (∀ ν t y, F ν (x t * y) = F ν y) ∧
    ∀ ν t y, F ν (a t * y) =
      Complex.exp ((d.exponent / (n : ℂ) + (ν i - ν j) + 1) * (t : ℂ)) * F ν y

/-- The inverse on a set of rotation slices extends to all arguments where the
root kernel is obtained from a slice by an affine change of root variable. -/
def KPRealQuarterTurnInverseStatement [NeZero n] : Prop :=
  i ≠ j → ∀ (d : RealCharacterData) (k x a : ℝ → E),
  k 0 = 1 → (∀ s t, k (s + t) = k s * k t) →
  (∀ θ ∈ Ioo 0 π, k (π / 2) * x (cotan θ) =
    x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k θ)) →
  (∀ θ ∈ Ioo 0 π, k (-(π / 2)) * x (cotan θ) =
    x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ - π))) →
  ∀ (F M : V → E → ℂ), KPRealRootLaws n i j d x a F →
    IsKPSelectedLocalContinuation volume gap d.exponent.re d.lFactor.denominator M id
      (turn (k (π / 2)) x F) →
  ∀ (ν ν' : V), ν' i = ν j → ν' j = ν i →
    -1 < d.exponent.re + (gap ν).re → d.exponent.re + (gap ν).re < 1 →
  ∀ (G : V → E → ℂ), KPRealRootLaws n i j d.inverse x a G →
  ∀ (T : Set E),
    (∀ g ∈ T, ∃ (B C : V → ℂ) (f : ℝ → ℂ),
      Differentiable ℂ B ∧ Differentiable ℂ C ∧ C ν' = 1 ∧ KPRealAngleAmplitude n d.parity.val f ∧
      (∀ η t, F η (k t * g) = B η * f t) ∧ (∀ η t, G η (k t * g) = C η * M ν (k t * g))) →
    (∀ y : E, ∃ (g : E) (s α : ℝ) (P : V → ℂ), g ∈ T ∧ α ≠ 0 ∧ Differentiable ℂ P ∧
      (∀ η t, turn (k (π / 2))⁻¹ x G η y t = P η * turn (k (π / 2))⁻¹ x G η g (s + α * t)) ∧
      P ν' * ((|α|⁻¹ : ℝ) : ℂ) * F ν g = F ν y) →
    ∃ N : V → E → ℂ,
      IsKPSelectedLocalContinuation volume gap (-d.exponent.re) d.inverse.lFactor.denominator N id
        (turn (k (π / 2))⁻¹ x G) ∧ ∀ y, N ν' y = n * F ν y

set_option maxHeartbeats 600000 in
theorem kpRealQuarterTurnInverse [NeZero n] : KPRealQuarterTurnInverseStatement
    (n := n) (i := i) (j := j) (E := E) := by
  intro hij d k x a hk₀ hk hpos hneg F M hF hM ν ν' hνi hνj hν hν₁ G hG T hT hmove
  let K := turn (k (π / 2))⁻¹ x G
  let Q := d.inverse.lFactor.denominator
  let Good := fun y : E => ∃ N : V → ℂ,
    DifferentiableOn ℂ N {η | -1 < -d.exponent.re + (gap η).re} ∧
      (∀ η, 0 < -d.exponent.re + (gap η).re → Measurable (K η y) ∧ Integrable (K η y) ∧
        Q (gap η + 1) * N η = Q (gap η) * ∫ t, K η y t) ∧ N ν' = n * F ν y
  have hbase (g : E) (hg : g ∈ T) : Good g := by
    obtain ⟨B, C, f, hB, hC, hC₁, hf, heF, heG⟩ := hT g hg
    have hc := kpRealCotangentContinuationPair (n := n) hij d f hf B hB
      (fun η t => M η (k t * g)) (fun t => hM.1 (k t * g))
    have hp : ∀ θ ∈ Ioo 0 π, k (π / 2) * x (cotan θ) =
        x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + 0)) := by
      simpa only [add_zero] using hpos
    have hm : ∀ θ ∈ Ioo 0 π, (k (π / 2))⁻¹ * x (cotan θ) =
        x (-Real.cos θ * Real.sin θ) * (a (Real.log (Real.sin θ)) * k (θ + -π)) := by
      have hk' : k (-(π / 2)) = (k (π / 2))⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← hk, neg_add_cancel, hk₀]
      simpa only [hk', sub_eq_add_neg] using hneg
    have hcot (η : V) (t : ℝ) : HasCotangentAmplitude (turn (k (π / 2)) x F η (k t * g))
        (fun θ => B η * f (θ + t)) (d.exponent / (n : ℂ) + (η i - η j)) := by
      have h := turn_amplitude hp (F η) _ (hF.1 η) (hF.2 η) (k t * g)
      simpa only [add_zero, ← mul_assoc, ← hk, heF] using h
    have hcot' (η : V) : HasCotangentAmplitude (K η g) (fun θ => C η * M ν (k (θ - π) * g))
        (d.inverse.exponent / (n : ℂ) + (η i - η j)) := by
      have h := turn_amplitude hm (G η) _ (hG.1 η) (hG.2 η) g
      simpa only [heG, sub_eq_add_neg] using h
    obtain ⟨N, hd, hi, he⟩ := hc (fun η hη t => ⟨_, hcot η t, (hM.2 η hη (k t * g)).2.2⟩)
      ν hν hν₁ C hC (fun η => K η g) (fun η _ => hcot' η)
    refine ⟨N, hd, hi, ?_⟩
    have h0 := heF ν 0
    rw [hk₀, one_mul] at h0
    rw [he ν' hνi hνj, hC₁, one_mul, h0, mul_left_comm]
  have hevery (y : E) : Good y := by
    obtain ⟨g, s, α, P, hg, hα, hP, hK, hval⟩ := hmove y
    obtain ⟨N, hd, hi, he⟩ := hbase g hg
    let J : ℂ := ((|α|⁻¹ : ℝ) : ℂ)
    refine ⟨fun η => P η * J * N η, (hP.differentiableOn.mul_const _).mul hd, ?_, ?_⟩
    · intro η hη
      obtain ⟨hm, hint, hI⟩ := hi η hη
      have hfun : K η y = fun t => P η * K η g (s + α * t) := funext (hK η)
      obtain ⟨hm', hi', hI'⟩ := affine_integral hm hint (P η) s α hα
      rw [hfun]
      refine ⟨hm', hi', ?_⟩
      dsimp only
      rw [hI', mul_left_comm _ (P η * J), hI, mul_left_comm (P η * J)]
    · dsimp only
      rw [he, ← hval, mul_left_comm]
  choose N hd hi he using hevery
  exact ⟨fun η y => N y η, ⟨hd, fun η hη y => hi y η hη⟩, he⟩

end Langlands.KazhdanPatterson
