import Langlands.Endoscopy.EllipticSL2.RealImage
import Langlands.Endoscopy.EllipticSL2.RealConeOrbitalTransfer
import Langlands.Endoscopy.EllipticSL2.TraceTests

/-! # Multiplication by a smooth function of half the trace -/

noncomputable section
open scoped MatrixGroups ContDiff QuadraticAlgebra Topology
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets
open Cone
attribute [local instance high] torusTopology
attribute [local instance] torus_compact
set_option autoImplicit false

variable (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ)

/-- Pointwise multiplication on group tests by a smooth function of the first
matrix coordinate, half the trace. -/
def halfTraceMul (hφ : ContDiff ℝ ∞ φ) : Module.End ℂ groupTests where
  toFun f := by
    refine ⟨(fun g => φ (matrixCoords g).1.1) * f.val, f.property.1.mul_left, ?_⟩
    obtain ⟨F, hF, he⟩ := f.property.2
    refine ⟨fun p => φ p.1.1 * F p, (hφ.comp (contDiff_fst.comp contDiff_fst)).mul hF, ?_⟩
    rw [← he]
    rfl
  map_add' f g := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun x => mul_left_comm _ _ _)

theorem halfTraceMul_apply (f : groupTests) (g : SL(2, ℝ)) :
    (halfTraceMul φ hφ f).val g = φ (matrixCoords g).1.1 * f.val g := rfl

theorem form_halfTraceMul {x ε : ℝ} (hx : x ^ 2 = 1) (he : ε ^ 2 = 1) (f : groupTests) :
    form hx he (halfTraceMul φ hφ f) = φ x * form hx he f := by
  change eval hx he _ = φ x * eval hx he _
  rw [eval, eval, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [halfTraceMul_apply, coords, mul_smul_comm]

theorem orbit_halfTraceMul {x ε : ℝ} {hx : x ^ 2 = 1} {he : ε ^ 2 = 1}
    (A : JordanMeasure hx he) (f : groupTests) :
    A.orbit (halfTraceMul φ hφ f) = φ x * A.orbit f := by
  rw [A.orbit_eq, A.orbit_eq, form_halfTraceMul, mul_left_comm]

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (L : ℂ) (t : ℝˣ)

theorem testTransfer_halfTraceMul (f : groupTests) (z : Torus d) :
    (testTransfer μ dt L t (halfTraceMul φ hφ f)).val z =
      φ z.val.val.re * (testTransfer μ dt L t f).val z := by
  by_cases hz : z.val.val.im = 0
  · rw [testTransfer_central μ dt L t _ hz, testTransfer_central μ dt L t _ hz]
    simp only [signed, LinearMap.sub_apply, form_halfTraceMul]
    ring
  have h (i : Bool) : groupOrbit μ (halfTraceMul φ hφ f).val (orbitRep z (-1) i) =
      φ z.val.val.re * groupOrbit μ f.val (orbitRep z (-1) i) := by
    rw [groupOrbit, groupOrbit, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    have ht : (g⁻¹ * orbitRep z (-1) i * g).val.trace = 2 * z.val.val.re := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
        Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, one_mul, orbitRep_trace, trace_embed]
    rw [Matrix.trace_fin_two] at ht
    simp only [halfTraceMul_apply, matrixCoords, ht, two_mul, add_self_div_two]
  rw [testTransfer_regular μ dt L t _ hz, testTransfer_regular μ dt L t _ hz]
  simp only [regularTransfer, ite_eq_left hz, h, Fintype.sum_bool]
  ring

theorem testTransfer_eq_of_re_eq (f : groupTests) {z w : Torus d}
    (h : z.val.val.re = w.val.val.re) :
    (testTransfer μ dt L t f).val z = (testTransfer μ dt L t f).val w := by
  have ht : torusTrace z = torusTrace w := by
    rw [torusTrace, torusTrace, trace_embed, trace_embed, h]
  rcases (torusTrace_eq_iff z w).mp ht with rfl | rfl
  · rfl
  · exact testTransfer_inv μ dt L t f w

variable [dt.IsHaarMeasure] (a : ℝˣ)

/-- A group test separating one regular half-trace from finitely many others,
with zero individual Jordan integrals over both central points. -/
theorem exists_halfTrace_separator (z : Torus d) (hz : z.val.val.im ≠ 0) (s : Finset ℝ) :
    ∃ f : groupTests, (realTransfer a μ dt t f).val z = 1 ∧
      (∀ w : Torus d, w.val.val.re ∈ s → w.val.val.re ≠ z.val.val.re →
        (realTransfer a μ dt t f).val w = 0) ∧
      ∀ {x ε : ℝ} {hx : x ^ 2 = 1} {he : ε ^ 2 = 1} (A : JordanMeasure hx he), A.orbit f = 0 := by
  classical
  have hr : z.val.val.re ^ 2 ≠ 1 := by
    have hn := norm_one z
    rw [QuadraticAlgebra.norm_def] at hn
    intro h
    apply mul_ne_zero (negative d).ne (pow_ne_zero 2 hz)
    linear_combination h - hn
  let U := {x : ℝ | x ^ 2 ≠ 1} ∩ (↑(s.erase z.val.val.re) : Set ℝ)ᶜ
  have ho : IsOpen U := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (s.erase z.val.val.re).finite_toSet.isClosed.isOpen_compl
  have hU : z.val.val.re ∈ U := ⟨hr, Finset.notMem_erase _ _⟩
  obtain ⟨ψ, hs, _, hd, _, h1⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hU)
  let b : ℝ → ℂ := fun x => ψ x
  have hb : ContDiff ℝ ∞ b := Complex.ofRealCLM.contDiff.comp hd
  have h0 (x : ℝ) (h : x ∉ U) : b x = 0 := by
    simp only [b, image_eq_zero_of_notMem_tsupport (f := ψ) (x := x) (fun hx => h (hs hx)),
      Complex.ofReal_zero]
  let g : torusTests d := ⟨fun _ => 1, HasCompactSupport.of_compactSpace _,
    fun _ => 1, contDiff_const, rfl⟩
  obtain ⟨f, hf⟩ := (mem_range_realTransfer a μ dt t g).mpr (fun _ => rfl)
  have hv (w : Torus d) : (realTransfer a μ dt t (halfTraceMul b hb f)).val w = b w.val.val.re := by
    change (testTransfer μ dt (realLambda a) t _).val w = _
    rw [testTransfer_halfTraceMul]
    change b _ * (realTransfer a μ dt t f).val w = _
    rw [hf]
    exact mul_one _
  refine ⟨halfTraceMul b hb f, ?_, fun w hw hne => ?_, fun {x ε hx he} A => ?_⟩
  · rw [hv]
    exact (congrArg Complex.ofReal h1).trans Complex.ofReal_one
  · rw [hv]
    exact h0 _ fun h => h.2 (Finset.mem_erase.mpr ⟨hne, hw⟩)
  · rw [orbit_halfTraceMul, h0 _ (fun h => h.1 hx), zero_mul]

end Langlands.Endoscopy.EllipticSL2.RealSheets
