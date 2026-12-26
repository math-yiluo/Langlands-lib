import Langlands.Stabilization.Ordinary.Spectral.ProperLocalization
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Localization of spectral tests by bounded real scalar multipliers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open MeasureTheory Filter Langlands.TraceFormula.Ordinary
open scoped Classical Topology

namespace Langlands.Stabilization.Ordinary.Spectral

namespace ScalarLocalization

variable {X T : Type*} [m : MeasurableSpace X] [AddCommGroup T] [Module ℂ T]
    {μ : Measure X} {V : X → T →ₗ[ℂ] ℂ}

/-- The transformed test space is stable under multiplication by `a`
up to null sets. The exceptional set may depend on the test. -/
def Acts (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) (a : X → ℝ) : Prop :=
  ∀ f, ∃ g, ∀ᵐ x ∂μ, V x g = (a x : ℂ) * V x f

namespace Acts

variable {a b : X → ℝ}

theorem const (c : ℝ) : Acts μ V (fun _ => c) := by
  intro f
  exact ⟨(c : ℂ) • f, ae_of_all _ fun x => by simp⟩

theorem add (ha : Acts μ V a) (hb : Acts μ V b) : Acts μ V (fun x => a x + b x) := by
  intro f
  obtain ⟨g, hg⟩ := ha f
  obtain ⟨k, hk⟩ := hb f
  refine ⟨g + k, ?_⟩
  filter_upwards [hg, hk] with x h₁ h₂
  rw [map_add, h₁, h₂, Complex.ofReal_add, add_mul]

theorem mul (ha : Acts μ V a) (hb : Acts μ V b) : Acts μ V (fun x => a x * b x) := by
  intro f
  obtain ⟨g, hg⟩ := hb f
  obtain ⟨k, hk⟩ := ha g
  refine ⟨k, ?_⟩
  filter_upwards [hg, hk] with x h₁ h₂
  rw [h₂, h₁, Complex.ofReal_mul, mul_assoc]

theorem pow (ha : Acts μ V a) (n : ℕ) : Acts μ V (fun x => a x ^ n) := by
  induction n with
  | zero => simpa using (const (μ := μ) (V := V) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul ha

theorem polynomial (ha : Acts μ V a) (p : Polynomial ℝ) :
    Acts μ V (fun x => p.eval (a x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n b => simpa only [Polynomial.eval_monomial] using (const b).mul (ha.pow n)

end Acts

/-- Strict positivity, including the prescribed zero value at the boundary. -/
theorem polynomials (R : ℝ) :
    ∃ p : ℕ → Polynomial ℝ, ∀ x : ℝ, |x| ≤ R →
      (∀ n, |(p n).eval x| ≤ 2) ∧
      Tendsto (fun n => (p n).eval x) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  let r (n : ℕ) (x : ℝ) := min 1 (n * max x 0)
  have approx (n : ℕ) := exists_polynomial_near_of_continuousOn (-R) R (r n)
    (by unfold r; fun_prop) (1 / ((n : ℝ) + 1)) (by positivity)
  choose p hp using approx
  refine ⟨p, fun x hx => ?_⟩
  have h (n : ℕ) := hp n x (abs_le.mp hx)
  constructor
  · intro n
    have hr : 0 ≤ r n x := le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    have hr' : r n x ≤ 1 := min_le_left _ _
    have he : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_self zero_le_one (by simp)
    exact abs_le.mpr (by constructor <;> linarith [(abs_lt.mp (h n)).1, (abs_lt.mp (h n)).2])
  · have he : Tendsto (fun n => (p n).eval x - r n x) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact (h n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hr : Tendsto (fun n => r n x) atTop (𝓝 (if 0 < x then 1 else 0)) := by
      split
      next hx =>
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / x)
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop k] with n hn
        have hnx : 1 ≤ (n : ℝ) * x :=
          (div_le_iff₀ hx).mp (hk.le.trans (Nat.cast_le.mpr hn))
        simp [r, max_eq_left hx.le, min_eq_left hnx]
      next hx => simp [r, max_eq_right (le_of_not_gt hx)]
    simpa only [sub_add_cancel, zero_add] using he.add hr

/-- A region approximated by uniformly bounded scalar
multipliers, with no assertion of uniform convergence at its boundary. -/
def Cut (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) (s : Set X) : Prop :=
  ∃ (p : ℕ → X → ℝ) (c : ℝ), 0 ≤ c ∧ (∀ j, Acts μ V (p j)) ∧
    ∀ᵐ x ∂μ, (∀ j, |p j x| ≤ c) ∧
      Tendsto (fun j => p j x) atTop (𝓝 (if x ∈ s then 1 else 0))

theorem cut_positive {s : Set X} {a : X → ℝ} {R : ℝ} (ha : Acts μ V a)
    (hb : ∀ᵐ x ∂μ, |a x| ≤ R) (hs : ∀ᵐ x ∂μ, x ∈ s ↔ 0 < a x) :
    Cut μ V s := by
  obtain ⟨p, hp⟩ := polynomials R
  refine ⟨fun n x => (p n).eval (a x), 2, by norm_num, fun n => ha.polynomial _, ?_⟩
  filter_upwards [hb, hs] with x hx hsx
  simpa only [hsx] using hp (a x) hx

theorem cut_inter {s t : Set X} (hs : Cut μ V s) (ht : Cut μ V t) :
    Cut μ V (s ∩ t) := by
  obtain ⟨p, c, hc, ha, hp⟩ := hs
  obtain ⟨q, d, hd, hb, hq⟩ := ht
  refine ⟨fun n x => p n x * q n x, c * d, mul_nonneg hc hd, fun n => (ha n).mul (hb n), ?_⟩
  filter_upwards [hp, hq] with x h₁ h₂
  refine ⟨fun n => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (h₁.1 n) (h₂.1 n) (abs_nonneg _) hc
  · by_cases h : x ∈ s <;> simp [h] at h₁ ⊢ <;> simpa [h] using h₁.2.mul h₂.2

structure Generators (μ : Measure X) (V : X → T →ₗ[ℂ] ℂ) where
  sets : Set (Set X)
  generate : m = MeasurableSpace.generateFrom sets
  positive : ∀ s ∈ sets, ∃ (a : X → ℝ) (R : ℝ), Acts μ V a ∧
    (∀ᵐ x ∂μ, |a x| ≤ R) ∧ (∀ᵐ x ∂μ, x ∈ s ↔ 0 < a x)
  tests : ℕ → T
  detect : ∀ᵐ x ∂μ, ∃ i, V x (tests i) ≠ 0

namespace Generators

variable (G : Generators μ V)

theorem cuts (s : Set X) (hs : s ∈ generatePiSystem G.sets) : Cut μ V s := by
  induction hs using generatePiSystem_induction with
  | base s hs =>
    obtain ⟨a, R, ha, hb, he⟩ := G.positive s hs
    exact cut_positive ha hb he
  | inter _ _ _ _ _ hu hv => exact cut_inter hu hv

def localization : TestLocalization μ (fun f x => V x f) where
  regions := generatePiSystem G.sets
  inter := isPiSystem_generatePiSystem _
  generate := by rw [generateFrom_generatePiSystem_eq]; exact G.generate
  tests := G.tests
  detect := G.detect
  approximate := by
    intro i s hs
    obtain ⟨p, c, _, ha, hp⟩ := G.cuts s hs
    choose f hf using fun n => ha n (G.tests i)
    refine ⟨f, ?_, 1, fun _ => G.tests i, c, fun j => ?_⟩
    · filter_upwards [hp, ae_all_iff.mpr hf] with x hx he
      have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx.2).mul_const
        (V x (G.tests i))
      by_cases hx : x ∈ s <;> simpa [he, Function.comp_def, hx] using h
    · filter_upwards [hp, hf j] with x hx he
      simp only [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, Fin.sum_univ_one]
      exact mul_le_mul_of_nonneg_right (hx.1 j) (norm_nonneg _)

end Generators
end ScalarLocalization

namespace UnitaryExpansion

open LeviInputs.Level
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe w u v
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,v} L Q t)

def localization (G : ScalarLocalization.Generators E.properμ (E.ops.ordinary S.ambient)) :
    TestLocalization E.properμ E.transform := G.localization

end UnitaryExpansion
end Langlands.Stabilization.Ordinary.Spectral
