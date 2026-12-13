import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Basic

/-! # Meromorphic continuation from a right half-plane

A function `S` that is continuous on a right half-plane away from the zeros of an analytic
function `P`, and agrees with a meromorphic function `M` on a dense set there, agrees with `M` on
a punctured neighbourhood of every point of the half-plane. Gluing `L S` on a smaller half-plane
with `L M` elsewhere then gives a meromorphic function on `ℂ`. -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology

namespace Langlands.Analysis.Meromorphic

/-- The right half-plane `{z | b < Re z}` is preconnected. -/
theorem isPreconnected_halfPlane (b : ℝ) : IsPreconnected {z : ℂ | b < z.re} :=
  (convex_halfSpace_re_gt (r := b)).isPreconnected

/-- The right half-plane `{z | b < Re z}` is open. -/
theorem isOpen_halfPlane (b : ℝ) : IsOpen {z : ℂ | b < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- **Local agreement on a half-plane.** Let `P` be analytic on the half-plane `H = {b₀ < Re z}`
and not identically zero there, let `S` be continuous on `H ∖ P⁻¹(0)`, let `M` be meromorphic,
and let `S = M` at the points of a set `E` that is dense in `H`, away from the zeros of `P`. Then
`S = M` on a punctured neighbourhood of every point of `H`. -/
theorem eventuallyEq_of_dense_eq_halfPlane {b₀ : ℝ} {S P M : ℂ → ℂ} {E : Set ℂ}
    (hP : AnalyticOnNhd ℂ P {z | b₀ < z.re}) (hP0 : ∃ z, b₀ < z.re ∧ P z ≠ 0)
    (hS : ContinuousOn S {z | b₀ < z.re ∧ P z ≠ 0}) (hM : Meromorphic M)
    (hE : ∀ z, b₀ < z.re → z ∈ closure E)
    (hEq : ∀ z ∈ E, b₀ < z.re → P z ≠ 0 → S z = M z) {z₀ : ℂ} (hz₀ : b₀ < z₀.re) :
    S =ᶠ[𝓝[≠] z₀] M := by
  have hPne : ∀ᶠ z in 𝓝[≠] z₀, P z ≠ 0 := by
    rcases (hP z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z₁, hz₁, hPz₁⟩ := hP0
      have hzero := hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_halfPlane b₀) hz₀ h
      exact hPz₁ (hzero hz₁)
    · exact h
  have hH : ∀ᶠ z in 𝓝[≠] z₀, b₀ < z.re :=
    nhdsWithin_le_nhds ((isOpen_halfPlane b₀).mem_nhds hz₀)
  have hMa := (hM z₀).eventually_analyticAt
  obtain ⟨O, hOopen, hz₀O, hO⟩ := mem_nhdsWithin.mp (hPne.and (hH.and hMa))
  let O' := O \ {z₀}
  have hO'open : IsOpen O' := hOopen.sdiff isClosed_singleton
  have hO'good : ∀ z ∈ O', P z ≠ 0 ∧ b₀ < z.re ∧ AnalyticAt ℂ M z := fun z hz =>
    hO ⟨hz.1, hz.2⟩
  have hSc : ContinuousOn S O' := hS.mono fun z hz => ⟨(hO'good z hz).2.1, (hO'good z hz).1⟩
  have hMc : ContinuousOn M O' := fun z hz => (hO'good z hz).2.2.continuousAt.continuousWithinAt
  have hsub : O' ⊆ closure (O' ∩ E) := fun z hz =>
    hO'open.inter_closure ⟨hz, hE z (hO'good z hz).2.1⟩
  have heq : EqOn S M (O' ∩ E) := fun z hz =>
    hEq z hz.2 (hO'good z hz.1).2.1 (hO'good z hz.1).1
  have heqO : EqOn S M O' := heq.of_subset_closure hSc hMc inter_subset_left hsub
  have hO'nhds : O' ∈ 𝓝[≠] z₀ := by
    rw [mem_nhdsWithin]
    exact ⟨O, hOopen, hz₀O, fun z hz => ⟨hz.1, hz.2⟩⟩
  exact Filter.mem_of_superset hO'nhds fun z hz => heqO hz

/-- Under the hypotheses of `eventuallyEq_of_dense_eq_halfPlane`, glue `L S` and `L M` at any
prescribed cutoff `b > b₀`. This allows the cutoff to be shared across a family of functions. -/
theorem exists_meromorphic_eq_halfPlane_of_lt {b₀ b : ℝ} (hbb : b₀ < b)
    {S P M L : ℂ → ℂ} {E : Set ℂ}
    (hP : AnalyticOnNhd ℂ P {z | b₀ < z.re}) (hP0 : ∃ z, b₀ < z.re ∧ P z ≠ 0)
    (hS : ContinuousOn S {z | b₀ < z.re ∧ P z ≠ 0}) (hM : Meromorphic M) (hL : Meromorphic L)
    (hE : ∀ z, b₀ < z.re → z ∈ closure E)
    (hEq : ∀ z ∈ E, b₀ < z.re → P z ≠ 0 → S z = M z) :
    ∃ Φ : ℂ → ℂ, Meromorphic Φ ∧
      (∀ z, b < z.re → Φ z = L z * S z) ∧ ∀ z, z.re < b → Φ z = L z * M z := by
  classical
  let Φ : ℂ → ℂ := fun z => if b < z.re then L z * S z else L z * M z
  refine ⟨Φ, fun z₀ => ?_, fun z hz => ite_eq_left_of_eq_true _ _ (eq_true hz),
    fun z hz => ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hz.le))⟩
  have hev : Φ =ᶠ[𝓝[≠] z₀] fun z => L z * M z := by
    by_cases hz₀ : b₀ < z₀.re
    · filter_upwards [eventuallyEq_of_dense_eq_halfPlane hP hP0 hS hM hE hEq hz₀] with z hz
      change (if b < z.re then L z * S z else L z * M z) = L z * M z
      split_ifs <;> simp [hz]
    · have hlt : ∀ᶠ z in 𝓝 z₀, z.re < b :=
        (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
          (lt_of_le_of_lt (not_lt.mp hz₀) hbb)
      filter_upwards [nhdsWithin_le_nhds hlt] with z hz
      exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hz.le))
  exact ((hL z₀).mul (hM z₀)).congr hev.symm

/-- Gluing across a positive cutoff strictly inside the half-plane of agreement. -/
theorem exists_meromorphic_eq_halfPlane {b₀ : ℝ} {S P M L : ℂ → ℂ} {E : Set ℂ}
    (hP : AnalyticOnNhd ℂ P {z | b₀ < z.re}) (hP0 : ∃ z, b₀ < z.re ∧ P z ≠ 0)
    (hS : ContinuousOn S {z | b₀ < z.re ∧ P z ≠ 0}) (hM : Meromorphic M) (hL : Meromorphic L)
    (hE : ∀ z, b₀ < z.re → z ∈ closure E)
    (hEq : ∀ z ∈ E, b₀ < z.re → P z ≠ 0 → S z = M z) :
    ∃ b : ℝ, 0 < b ∧ b₀ < b ∧ ∃ Φ : ℂ → ℂ, Meromorphic Φ ∧
      (∀ z, b < z.re → Φ z = L z * S z) ∧ ∀ z, z.re < b → Φ z = L z * M z := by
  let b := max b₀ 0 + 1
  have hb : 0 < b := (le_max_right b₀ 0).trans_lt (lt_add_one _)
  have hbb : b₀ < b := (le_max_left b₀ 0).trans_lt (lt_add_one _)
  exact ⟨b, hb, hbb, exists_meromorphic_eq_halfPlane_of_lt hbb hP hP0 hS hM hL hE hEq⟩

end Langlands.Analysis.Meromorphic
