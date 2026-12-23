import Langlands.Stabilization.Ordinary.Spectral.CharacterCoordinates
import Langlands.Stabilization.Ordinary.Spectral.SliceComparison

/-! # Extending discrete trace coefficients to larger character families -/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Classical
open Filter Langlands.Global Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open DiscretePowers AdelicDiscrete DiscreteCoverage

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A)

/-- Ordinary support in the selected slice. -/
abbrev AtLabel (i : ι) (t : ℝ) (ν : P.Ω i) :=
  {π : (A.site i).data.Support t // (A.site i).data.tag π ∈ fibre (P.coord i) ν}

/-- Character coordinates extending the ordinary support. The extra
characters have no unitarity requirement. -/
structure Extension (i : ι) (t : ℝ) (ν : P.Ω i) where
  Index : Type z
  chars : CharacterCoordinates (A.site i).Test Index
  loc : P.AtLabel i t ν ↪ Index
  agrees : ∀ π x, chars.eval x (loc π) =
    character (A.site i).data ((A.site i).data.tag π.val) x

namespace Extension

variable {P} {i : ι} {t : ℝ} {ν : P.Ω i} (E : P.Extension i t ν)

/-- The ordinary coefficient with zero values on the additional indices. -/
def ordinary : E.Index → ℂ :=
  Function.extend E.loc (fun π => aDisc (A.site i).data ((A.site i).data.tag π.val)) 0

@[simp] theorem ordinary_loc (π : P.AtLabel i t ν) :
    E.ordinary (E.loc π) = aDisc (A.site i).data ((A.site i).data.tag π.val) :=
  E.loc.injective.extend_apply _ _ _

theorem ordinary_outside {ρ : E.Index} (h : ρ ∉ Set.range E.loc) : E.ordinary ρ = 0 := by
  exact Function.extend_apply' _ _ _ h

theorem trace_eval (x : (A.site i).Test) :
    P.traceSlice i id ν t x = ∑' π : P.AtLabel i t ν,
      E.ordinary (E.loc π) * E.chars.eval x (E.loc π) := by
  simp only [ordinary_loc, E.agrees]
  rfl

theorem trace_test (ρ : E.Index) :
    P.traceSlice i id ν t (E.chars.test ρ) = E.ordinary ρ := by
  rw [E.trace_eval, E.chars.eval_test]
  by_cases h : ρ ∈ Set.range E.loc
  · obtain ⟨π, rfl⟩ := h
    rw [tsum_eq_single π]
    · simp
    · intro π' hne
      rw [Finsupp.single_eq_of_ne (E.loc.injective.ne hne), mul_zero]
  · rw [E.ordinary_outside h]
    refine (hasSum_zero.congr_fun fun π => ?_).tsum_eq
    rw [Finsupp.single_eq_of_ne (show E.loc π ≠ ρ from fun he => h ⟨π, he⟩), mul_zero]

theorem trace_kernel : E.chars.eval.ker ≤ (P.traceSlice i id ν t).ker := by
  intro x hx
  rw [LinearMap.mem_ker, E.trace_eval, LinearMap.mem_ker.mp hx]
  simp

theorem trace_expansion (x : (A.site i).Test) :
    HasSum (fun ρ => E.ordinary ρ * E.chars.eval x ρ) (P.traceSlice i id ν t x) := by
  simpa only [E.trace_test] using E.chars.expansion _ E.trace_kernel x

/-- Coefficients read off the endoscopic sum at this parameter. -/
def endoscopic (ρ : E.Index) := P.endoscopicSlice i id ν t (E.chars.test ρ)

theorem endoscopic_expansion (h : E.chars.eval.ker ≤ (P.endoscopicSlice i id ν t).ker)
    (x : (A.site i).Test) :
    HasSum (fun ρ => E.endoscopic ρ * E.chars.eval x ρ) (P.endoscopicSlice i id ν t x) :=
  E.chars.expansion _ h x

theorem endoscopic_quasi (hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit) :
    E.endoscopic = E.ordinary := by
  funext ρ
  rw [endoscopic, P.endoscopicSlice_quasi i hq, E.trace_test]

/-- Apply the comparison only on extensions of tests at sufficiently
large finite sets of places. -/
theorem eq_of_comparison (W : Finset (Place F))
    (h : ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f,
      P.differenceSliceAt i t M f ν = 0) : E.endoscopic = E.ordinary := by
  funext ρ
  rw [endoscopic, ← E.trace_test ρ]
  obtain ⟨V, hV, M, rfl, r, f, hf⟩ :=
    ((eventually_ge_atTop W).and (eventually_range (A.site i).level (E.chars.test ρ))).exists
  rw [← hf]
  exact sub_eq_zero.mp (h M r hV f)

theorem eq_iff_comparison (W : Finset (Place F))
    (hk : E.chars.eval.ker ≤ (P.endoscopicSlice i id ν t).ker) :
    E.endoscopic = E.ordinary ↔
      ∀ M, Refines (A.site i).level M → W ⊆ M.V → ∀ f, P.differenceSliceAt i t M f ν = 0 := by
  refine ⟨fun he M _ _ f => ?_, E.eq_of_comparison W⟩
  apply sub_eq_zero.mpr
  apply (E.endoscopic_expansion hk (extend M f)).unique
  rw [he]
  exact E.trace_expansion (extend M f)

end Extension

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
