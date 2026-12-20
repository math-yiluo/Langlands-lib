import Langlands.Global.GeneralLinearResidualQuotientAlgebra
import Langlands.LocalFactor.Archimedean.GammaStripGrowth

/-! # Strip estimates for quotients specified in a right half-plane -/

noncomputable section
open Filter Set
open scoped Topology
set_option autoImplicit false
namespace Langlands.ComplexAnalysis
open Langlands.LocalFactor.Archimedean
open private eventually_ne_zero_of_entire from Langlands.Global.GeneralLinearResidualQuotientAlgebra

/-- On some right half-plane `f` agrees with a quotient of entire functions
of exponential growth on vertical strips, with denominator nonzero there. -/
def HasStripQuotientExtension (f : ℂ → ℂ) : Prop :=
  ∃ D N : ℂ → ℂ, Differentiable ℂ D ∧ Differentiable ℂ N ∧
    HasStripExponentialGrowth D ∧ HasStripExponentialGrowth N ∧
    ∃ A : ℝ, ∀ z : ℂ, A < z.re → D z ≠ 0 ∧ D z * f z = N z

namespace HasStripQuotientExtension
variable {f g : ℂ → ℂ}

theorem congr (hf : HasStripQuotientExtension f) (A : ℝ)
    (he : ∀ z : ℂ, A < z.re → f z = g z) : HasStripQuotientExtension g := by
  obtain ⟨D, N, hD, hN, hd, hn, B, h⟩ := hf
  refine ⟨D, N, hD, hN, hd, hn, max A B, fun z hz => ?_⟩
  rw [← he z (lt_of_le_of_lt (le_max_left _ _) hz)]
  exact h z (lt_of_le_of_lt (le_max_right _ _) hz)

theorem entire (hf : Differentiable ℂ f) (hg : HasStripExponentialGrowth f) :
    HasStripQuotientExtension f :=
  ⟨1, f, differentiable_const _, hf, .const _, hg, 0, fun _ _ => ⟨one_ne_zero, one_mul _⟩⟩

theorem const (c : ℂ) : HasStripQuotientExtension fun _ => c :=
  entire (differentiable_const _) (.const _)

theorem add (hf : HasStripQuotientExtension f) (hg : HasStripQuotientExtension g) :
    HasStripQuotientExtension (fun z => f z + g z) := by
  obtain ⟨D, N, hD, hN, hd, hn, A, h⟩ := hf
  obtain ⟨E, M, hE, hM, he, hm, B, k⟩ := hg
  refine ⟨D * E, E * N + D * M, hD.mul hE, (hE.mul hN).add (hD.mul hM), hd.mul he,
    (he.mul hn).add (hd.mul hm), max A B, fun z hz => ?_⟩
  obtain ⟨hz₁, hf⟩ := h z (max_lt_iff.mp hz).1
  obtain ⟨hz₂, hg⟩ := k z (max_lt_iff.mp hz).2
  refine ⟨mul_ne_zero hz₁ hz₂, ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply, ← hf, ← hg]
  ring

theorem mul (hf : HasStripQuotientExtension f) (hg : HasStripQuotientExtension g) :
    HasStripQuotientExtension (fun z => f z * g z) := by
  obtain ⟨D, N, hD, hN, hd, hn, A, h⟩ := hf
  obtain ⟨E, M, hE, hM, he, hm, B, k⟩ := hg
  refine ⟨D * E, N * M, hD.mul hE, hN.mul hM, hd.mul he, hn.mul hm,
    max A B, fun z hz => ?_⟩
  obtain ⟨hz₁, hf⟩ := h z (max_lt_iff.mp hz).1
  obtain ⟨hz₂, hg⟩ := k z (max_lt_iff.mp hz).2
  refine ⟨mul_ne_zero hz₁ hz₂, ?_⟩
  simp only [Pi.mul_apply, ← hf, ← hg, mul_mul_mul_comm (D z) (E z)]

theorem sum {ι : Type*} (s : Finset ι) {x : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, HasStripQuotientExtension (x i)) :
    HasStripQuotientExtension (fun z => ∑ i ∈ s, x i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem div_add (hf : HasStripQuotientExtension f) (d : ℂ) {c : ℝ} (hc : 0 < c) :
    HasStripQuotientExtension (fun z => f ((z + d) / c)) := by
  obtain ⟨D, N, hD, hN, hd, hn, A, h⟩ := hf
  have ha : Differentiable ℂ (fun z : ℂ => (z + d) / c) := by fun_prop
  refine ⟨_, _, hD.comp ha, hN.comp ha, hd.div_add d hc, hn.div_add d hc,
    A * c - d.re, fun z hz => h _ ?_⟩
  rw [Complex.div_ofReal_re, Complex.add_re]
  exact (lt_div_iff₀ hc).mpr (sub_lt_iff_lt_add.mp hz)

theorem translate (hf : HasStripQuotientExtension f) (d : ℂ) :
    HasStripQuotientExtension (fun z => f (z + d)) := by
  simpa using hf.div_add d (c := 1) zero_lt_one

theorem gamma : HasStripQuotientExtension Complex.Gamma := by
  refine ⟨fun z => (Complex.Gamma z)⁻¹, 1, ?_, differentiable_const _,
    hasStripExponentialGrowth_inv_Gamma, .const _, 0, fun z hz => ?_⟩
  · simpa only [one_div] using Complex.differentiable_one_div_Gamma
  · have h := Complex.Gamma_ne_zero_of_re_pos hz
    exact ⟨inv_ne_zero h, inv_mul_cancel₀ h⟩

theorem inv_gamma : HasStripQuotientExtension (fun z => (Complex.Gamma z)⁻¹) := by
  apply entire _ hasStripExponentialGrowth_inv_Gamma
  simpa only [one_div] using Complex.differentiable_one_div_Gamma

/-- Any entire presentation agreeing after clearing denominators in a
right half-plane inherits the quotient bound, even with extra zeros. -/
theorem growth (hf : HasStripQuotientExtension f) {D N : ℂ → ℂ}
    (hd : Differentiable ℂ D) (hn : Differentiable ℂ N)
    (B : ℝ) (he : ∀ z : ℂ, B < z.re → D z * f z = N z) :
    HasRightQuotientGrowth (fun z => (D z)⁻¹ * N z) := by
  by_cases hD : ∃ z, D z ≠ 0
  · obtain ⟨E, M, hE, hM, he', hm, A, h⟩ := hf
    let z₀ : ℂ := ((max A B + 1 : ℝ) : ℂ)
    have hz : max A B < z₀.re := by simp [z₀]
    have ha : AnalyticOnNhd ℂ (E * N) univ := fun z _ => (hE.mul hn).analyticAt z
    have hb : AnalyticOnNhd ℂ (D * M) univ := fun z _ => (hd.mul hM).analyticAt z
    have eq : E * N = D * M := by
      refine ha.eq_of_eventuallyEq hb (show E * N =ᶠ[𝓝 z₀] D * M from ?_)
      filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hz)] with z hz'
      obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (show max A B < z.re from hz')
      simp only [Pi.mul_apply, ← (h z h₁).2, ← he z h₂]
      ring
    refine ⟨E, M, hE, ⟨z₀, (h z₀ (max_lt_iff.mp hz).1).1⟩, he', .of_strip hm, ?_⟩
    filter_upwards [eventually_ne_zero_of_entire hd hD] with z hdz
    have heq := congrFun eq z
    simp only [Pi.mul_apply] at *
    rw [mul_left_comm, heq, inv_mul_cancel_left₀ hdz]
  · push Not at hD
    simp only [hD, inv_zero, zero_mul]
    exact .const 0

end HasStripQuotientExtension
end Langlands.ComplexAnalysis
