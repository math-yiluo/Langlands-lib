import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionInputs
import Langlands.Shimura.PEL.HarrisKottwitzTemperedTrace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Order.Interval.Set.Infinite

/-! # Integral traces off the tempered spectrum from the basic trace expansion

The expansion `HarrisBasicTraceExpansionStatement` implies
`HarrisIntegralTraceExtensionStatement`: the traces of a basic trace family vanish when the
tempered traces vanish off the dual infinitesimal character, by holomorphy in the continuous
parameter, and the remaining tempered terms have integral traces. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

/-- An entire function of one complex variable vanishing at `s i` for every real `s` outside a
finite set vanishes identically. -/
theorem eq_zero_of_differentiable_of_imaginaryAxis {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {T : Set ℝ} (hT : T.Finite) (h : ∀ s ∉ T, g (s * Complex.I) = 0) (w : ℂ) : g w = 0 := by
  have hA : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨r, hr, hrU⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨s, hs⟩ := ((Set.Ioo_infinite hr).sdiff hT).nonempty
    refine ⟨s * Complex.I, hrU ⟨?_, ?_⟩, h s hs.2⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1.1]
      exact hs.1.2
    · simp [hs.1.1.ne']
  exact hA.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) hfreq (Set.mem_univ w)

/-- An entire function on `ℂ^d` vanishing at the imaginary points `i t` outside a finite set
of `t ∈ ℝ^d` vanishes on the complex line through `i y` in a real direction `e` along
which the exceptional set is met only finitely often. -/
theorem eq_zero_on_line_of_differentiable_of_imaginary {d : ℕ} {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {S : Set (Fin d → ℝ)}
    (h : ∀ t ∉ S, F (fun l => (t l : ℂ) * Complex.I) = 0) (y e : Fin d → ℝ)
    (hT : {s : ℝ | y + s • e ∈ S}.Finite) (w : ℂ) :
    F (fun l => (y l : ℂ) * Complex.I + w * (e l : ℂ)) = 0 := by
  have hline : Differentiable ℂ fun w : ℂ => fun l => (y l : ℂ) * Complex.I + w * (e l : ℂ) :=
    differentiable_pi.2 fun l => (differentiable_const _).add (differentiable_id.mul_const _)
  refine eq_zero_of_differentiable_of_imaginaryAxis (g := fun w : ℂ =>
    F (fun l => (y l : ℂ) * Complex.I + w * (e l : ℂ))) (hF.comp hline) hT (fun s hs => ?_) w
  have hpt : (fun l => (y l : ℂ) * Complex.I + ((s : ℂ) * Complex.I) * (e l : ℂ)) =
      fun l => (((y + s • e) l : ℝ) : ℂ) * Complex.I := by
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  change F (fun l => (y l : ℂ) * Complex.I + ((s : ℂ) * Complex.I) * (e l : ℂ)) = 0
  rw [hpt]
  exact h _ hs

/-- An entire function on `ℂ^d`, `d > 0`, vanishing at the imaginary points `i t` for all
`t ∈ ℝ^d` outside a finite set vanishes identically. -/
theorem eq_zero_of_differentiable_of_imaginary_off_finite {d : ℕ} (hd : 0 < d) {F : (Fin d → ℂ) → ℂ}
    (hF : Differentiable ℂ F) {S : Set (Fin d → ℝ)} (hS : S.Finite)
    (h : ∀ t ∉ S, F (fun l => (t l : ℂ) * Complex.I) = 0) (z : Fin d → ℂ) : F z = 0 := by
  have himag : ∀ t : Fin d → ℝ, F (fun l => (t l : ℂ) * Complex.I) = 0 := by
    intro t
    let e : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
    have hT : {s : ℝ | t + s • e ∈ S}.Finite := by
      refine hS.preimage fun s _ s' _ hss' => ?_
      have h0 := congrFun hss' ⟨0, hd⟩
      simpa [e] using h0
    have := eq_zero_on_line_of_differentiable_of_imaginary hF h t e hT 0
    simpa using this
  have hz : z = fun l => (((fun l => (z l).im) l : ℝ) : ℂ) * Complex.I +
      (1 : ℂ) * (((fun l => (z l).re) l : ℝ) : ℂ) := by
    funext l
    rw [one_mul, add_comm]
    exact (Complex.re_add_im (z l)).symm
  rw [hz]
  refine eq_zero_on_line_of_differentiable_of_imaginary hF (S := ∅) (fun t _ => himag t) _ _ ?_ 1
  simp

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {D C} in
/-- The trace of a `K_∞`-finite test function on a basic trace family vanishes at every
parameter if it vanishes on all constituents at all imaginary parameters outside a finite
set. -/
theorem BasicTraceFamily.trace_eq_zero {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁}
    (B : BasicTraceFamily.{u,v,w,h} D C χ μ) {f : TestFunction σ χ}
    (hf : IsLeftCompactFinite D C f.toFun) {S : Set (Fin B.dim → ℝ)} (hS : S.Finite)
    (h : ∀ t ∉ S, ∀ k, (B.constituent t k).HasTrace μ f.toFun 0) (ν : Fin B.dim → ℂ) :
    B.trace f ν = 0 :=
  eq_zero_of_differentiable_of_imaginary_off_finite B.dim_pos (B.differentiable_trace f hf) hS
    (fun t ht => by simpa using B.trace_imaginary f hf t (fun _ => 0) (h t ht)) ν

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The basic trace expansion implies the extension of integral dual-infinitesimal-character
traces from the tempered representations to all irreducible admissible representations. -/
def HarrisIntegralTraceExtensionReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisBasicTraceExpansionStatement.{u,v,w,a,h} D C ρ →
    HarrisIntegralTraceExtensionStatement.{u,v,w,a,h} D C ρ

/-- The traces of the basic trace families in the expansion vanish, and the traces on the
tempered terms give the two properties of `HasIntegralDualTraces`. -/
theorem harrisIntegralTraceExtensionReduction [FiniteDimensional L W] :
    HarrisIntegralTraceExtensionReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hexp hρ χ _hχ μ hμ f hf htemp P hP
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hfin, hexpand⟩ := hexp hρ χ μ hμ P hP
  have hB : ∀ j, (B j).trace f (ν j) = 0 := fun j =>
    (B j).trace_eq_zero hf (hfin j) (fun t ht k => (htemp _
      ((B j).hasCentralCharacter_constituent t k) ((B j).isTempered_constituent t k)).1
        fun hd => ht ⟨k, hd⟩) (ν j)
  refine ⟨fun hnP => ?_, fun hdP => ?_⟩
  · have hc : ∀ i, (Q i).HasTrace μ f.toFun ((fun _ => (0 : ℂ)) i) := fun i =>
      (htemp (Q i) (hQ i).2.1 (hQ i).1).1 fun hd => hnP ((hQ i).2.2.mp hd)
    simpa [hB] using hexpand f hf (fun _ => 0) hc
  · choose z hz using fun i => (htemp (Q i) (hQ i).2.1 (hQ i).1).2 ((hQ i).2.2.mpr hdP)
    refine ⟨∑ i, a i * z i, ?_⟩
    have := hexpand f hf (fun i => (z i : ℂ)) hz
    simpa [hB] using this

end Langlands.Shimura.KottwitzReal
