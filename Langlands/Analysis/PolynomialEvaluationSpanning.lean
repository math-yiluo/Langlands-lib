import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-! # Evaluations spanning the dual of a space of polynomial functions

For a finite-dimensional space `𝒫` of functions on a set `V` and a subset `S ⊆ V` on which no
nonzero element of `𝒫` vanishes, every linear functional on `𝒫` is a finite linear combination of
evaluations at points of `S`. For the polynomial functions of bounded degree on a
finite-dimensional real normed space this applies to every set `S` whose closure contains a
nonempty open set, in particular to a subset of full measure of a nonempty open set. -/

noncomputable section

open MeasureTheory Topology

set_option autoImplicit false

namespace Langlands.Analysis

open Langlands.Global

section Abstract

variable {V : Type*}

/-- **Evaluations at a separating set span the dual.** Let `𝒫` be a finite-dimensional space of
complex functions on `V` and `S ⊆ V` a set such that the only element of `𝒫` vanishing on `S` is
`0`. Then every linear functional `L` on `𝒫` is a finite linear combination of evaluations at
points of `S`. -/
theorem exists_finsupp_eval_of_separating (Pol : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ Pol]
    (S : Set V) (hS : ∀ p ∈ Pol, (∀ s ∈ S, p s = 0) → p = 0) (L : Pol →ₗ[ℂ] ℂ) :
    ∃ c : S →₀ ℂ, ∀ p : Pol, L p = c.sum fun s a => a * (p : V → ℂ) s := by
  let ev : S → Pol →ₗ[ℂ] ℂ := fun s => (LinearMap.proj (s : V)).comp Pol.subtype
  have h : ⨅ s, LinearMap.ker (ev s) ≤ LinearMap.ker L := by
    intro p hp
    have hp0 : p = 0 := by
      apply Subtype.ext
      refine hS p.1 p.2 fun s hs => ?_
      exact LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hp ⟨s, hs⟩)
    rw [hp0]
    exact Submodule.zero_mem _
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (FiniteDimensional.mem_span_of_iInf_ker_le_ker h)
  refine ⟨c, fun p => ?_⟩
  rw [← hc]
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- **Integrals of a family in a finite-dimensional function space, on a subset.** Let `U` be a
finite-dimensional space of complex functions on `V`, `C ⊆ V`, and `w_y ∈ U` a family such that
`y ↦ w_y(v)` is integrable for every `v ∈ C`. Then some `q ∈ U` has `∫ w_y(v) dm(y) = q(v)` for
all `v ∈ C`. -/
theorem exists_mem_eq_integral_on {Y : Type*} [MeasurableSpace Y] (m : Measure Y)
    (U : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ U] (C : Set V) {w : Y → V → ℂ}
    (hw : ∀ y, w y ∈ U) (hi : ∀ v ∈ C, Integrable (fun y => w y v) m) :
    ∃ q ∈ U, ∀ v ∈ C, ∫ y, w y v ∂m = q v := by
  let res : (V → ℂ) →ₗ[ℂ] (C → ℂ) := LinearMap.funLeft ℂ ℂ (Subtype.val : C → V)
  have hmem := Langlands.Archimedean.InductionStages.integral_mem m (U.map res)
    (w := fun y => res (w y)) (fun y => Submodule.mem_map_of_mem (hw y))
    (fun x => hi x.1 x.2)
  obtain ⟨q, hq, hqe⟩ := hmem
  exact ⟨q, hq, fun v hv => (congrFun hqe ⟨v, hv⟩).symm⟩

end Abstract

section Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polynomial functions on a finite-dimensional real normed space are real analytic. -/
theorem analyticOnNhd_of_mem_polynomialFunctions {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) : AnalyticOnNhd ℝ p Set.univ := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, -, ℓ, rfl⟩ := hf
    refine Finset.analyticOnNhd_fun_prod _ fun j _ => ?_
    have h1 : AnalyticOnNhd ℝ (fun v : E => (ℓ j).toContinuousLinearMap v) Set.univ :=
      (ℓ j).toContinuousLinearMap.analyticOnNhd _
    exact (Complex.ofRealCLM.analyticOnNhd Set.univ).comp h1 fun _ _ => Set.mem_univ _
  | zero => exact analyticOnNhd_const
  | add f g _ _ hf hg => exact hf.add hg
  | smul c f _ hf => exact hf.const_smul

/-- Polynomial functions on a finite-dimensional real normed space are continuous. -/
theorem continuous_of_mem_polynomialFunctions {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) : Continuous p :=
  continuousOn_univ.mp (analyticOnNhd_of_mem_polynomialFunctions hp).continuousOn

/-- A polynomial function vanishing on a set whose closure contains a nonempty open set is
zero. -/
theorem eq_zero_of_mem_polynomialFunctions_of_subset_closure {d : ℕ} {p : E → ℂ}
    (hp : p ∈ polynomialFunctions E d) {U S : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hUS : U ⊆ closure S) (h0 : ∀ s ∈ S, p s = 0) : p = 0 := by
  have hcl : IsClosed {x : E | p x = 0} :=
    isClosed_eq (continuous_of_mem_polynomialFunctions hp) continuous_const
  have hU0 : ∀ x ∈ U, p x = 0 := fun x hx => closure_minimal (fun s hs => h0 s hs) hcl (hUS hx)
  obtain ⟨z₀, hz₀⟩ := hne
  have hev : p =ᶠ[𝓝 z₀] 0 := Filter.eventuallyEq_of_mem (hU.mem_nhds hz₀) hU0
  have h := (analyticOnNhd_of_mem_polynomialFunctions hp).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z₀) hev
  funext x
  exact h (Set.mem_univ x)

/-- **Evaluations on a dense subset of an open set span the dual of the polynomial functions.**
If the closure of `S` contains a nonempty open set, every linear functional on the polynomial
functions of degree at most `d` is a finite linear combination of evaluations at points of
`S`. -/
theorem exists_finsupp_eval_polynomialFunctions (d : ℕ) {U S : Set E} (hU : IsOpen U)
    (hne : U.Nonempty) (hUS : U ⊆ closure S) (L : polynomialFunctions E d →ₗ[ℂ] ℂ) :
    ∃ c : S →₀ ℂ, ∀ p : polynomialFunctions E d, L p = c.sum fun s a => a * (p : E → ℂ) s := by
  have : FiniteDimensional ℂ (polynomialFunctions E d) := finiteDimensional_polynomialFunctions d
  exact exists_finsupp_eval_of_separating _ S
    (fun p hp h0 => eq_zero_of_mem_polynomialFunctions_of_subset_closure hp hU hne hUS h0) L

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A subset of full measure of an open set, for a measure that is positive on nonempty open
sets, is dense in it. -/
theorem subset_closure_of_measure_diff_eq_zero [MeasurableSpace E] (μ : Measure E)
    [μ.IsOpenPosMeasure] {U S : Set E}
    (hU : IsOpen U) (h0 : μ (U \ S) = 0) : U ⊆ closure S := by
  intro x hx
  rw [mem_closure_iff]
  intro O hO hxO
  by_contra hcon
  have hsub : O ∩ U ⊆ U \ S := fun y hy => ⟨hy.2, fun hyS => hcon ⟨y, hy.1, hyS⟩⟩
  have hpos : 0 < μ (O ∩ U) := (hO.inter hU).measure_pos μ ⟨x, hxO, hx⟩
  exact hpos.ne' (measure_mono_null hsub h0)

/-- **Integrals of a polynomial family.** Let `G(x, y) = e^{ε(x)} P_y(x)` with `P_y` a polynomial
function of degree at most `d` in `x` for every `y`, and suppose that `y ↦ G(x, y)` is integrable
for almost every `x` of a nonempty open set `U`, for a measure `vol` that is positive on nonempty
open sets. Then `y ↦ G(x, y)` is integrable for every `x`, and
`∫ G(x, y) dy = e^{ε(x)} P̄(x)` for a polynomial function `P̄` of degree at most `d`. -/
theorem integrable_and_integral_of_polynomial_family [MeasurableSpace E] {Y : Type*}
    [MeasurableSpace Y] (vol : Measure E) [vol.IsOpenPosMeasure] (m : Measure Y) {d : ℕ}
    {G : E → Y → ℂ} {ex : E → ℂ}
    (hG : ∀ y, ∃ P ∈ polynomialFunctions E d, ∀ x, G x y = Complex.exp (ex x) * P x)
    {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (hae : ∀ᵐ x ∂vol, x ∈ U → Integrable (G x) m) :
    (∀ x, Integrable (G x) m) ∧
      ∃ Pbar ∈ polynomialFunctions E d, ∀ x, ∫ y, G x y ∂m = Complex.exp (ex x) * Pbar x := by
  choose P hP hGP using hG
  let S : Set E := {x | Integrable (G x) m}
  have h0 : vol (U \ S) = 0 := by
    rw [ae_iff] at hae
    have hsub : U \ S ⊆ {a | ¬(a ∈ U → Integrable (G a) m)} := fun x hx h => hx.2 (h hx.1)
    exact measure_mono_null hsub hae
  have hUS := subset_closure_of_measure_diff_eq_zero vol hU h0
  have hPint : ∀ s ∈ S, Integrable (fun y => P y s) m := by
    intro s hs
    have he : (fun y => P y s) = fun y => Complex.exp (-ex s) * G s y := by
      funext y
      rw [hGP y s, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [he]
    exact Integrable.const_mul hs _
  have hall : ∀ x, Integrable (fun y => P y x) m := by
    intro x₀
    let L : polynomialFunctions E d →ₗ[ℂ] ℂ :=
      (LinearMap.proj x₀).comp (polynomialFunctions E d).subtype
    obtain ⟨c, hc⟩ := exists_finsupp_eval_polynomialFunctions d hU hne hUS L
    have he : (fun y => P y x₀) = fun y => ∑ s ∈ c.support, c s * P y s := by
      funext y
      exact hc ⟨P y, hP y⟩
    rw [he]
    exact integrable_finsetSum _ fun s _ => (hPint s s.2).const_mul _
  have hGint : ∀ x, Integrable (G x) m := by
    intro x
    have he : G x = fun y => Complex.exp (ex x) * P y x := funext fun y => hGP y x
    rw [he]
    exact (hall x).const_mul _
  refine ⟨hGint, fun x => ∫ y, P y x ∂m, ?_, fun x => ?_⟩
  · have : FiniteDimensional ℂ (polynomialFunctions E d) := finiteDimensional_polynomialFunctions d
    exact Langlands.Archimedean.InductionStages.integral_mem m _ hP hall
  · simp_rw [hGP _ x]
    exact integral_const_mul _ _

end Polynomial

end Langlands.Analysis
