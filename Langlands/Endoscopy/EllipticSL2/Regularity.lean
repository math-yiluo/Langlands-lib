import Langlands.Endoscopy.EllipticSL2.RegularTransfer
import Langlands.Endoscopy.EllipticSL2.UniformOrbit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Order.Ring.IsNonarchimedean

/-! # Continuity and local constancy of elliptic transfer on regular elements -/

noncomputable section

open scoped MatrixGroups Topology
open Filter MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] {d : F} [Fact (¬ IsSquare d)]
  {z : Torus d} {u : Fˣ} {v : AbsoluteValue F ℝ}

theorem absoluteValue_eventually_eq (hv : Continuous v) (hna : IsNonarchimedean v)
    {a : F} (ha : a ≠ 0) : ∀ᶠ b in 𝓝 a, v b = v a := by
  have he : Continuous (fun x => v (x - a)) := hv.comp (continuous_id.sub continuous_const)
  have hlt : v (a - a) < v a := by simpa using v.pos ha
  filter_upwards [he.continuousAt.eventually (gt_mem_nhds hlt)] with b hb
  have h : v (b - a) < v a := hb
  simpa using hna.add_eq_right_of_lt v.map_neg h

variable [ProperSpace F] [CharZero F]

theorem normWeight_eventually_eq (hl : LocalClasses d) {a : F} (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, normWeight d b = normWeight d a := by
  have h : ∀ᶠ x : F in 𝓝 1, normWeight d x = 1 := by
    have he := (hasStrictDerivAt_pow 2 (1 : F)).map_nhds_eq (by norm_num)
    simp only [one_pow] at he
    rw [← he]
    change ∀ᶠ x : F in 𝓝 1, normWeight d (x ^ 2) = 1
    filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : F) ≠ 0)] with x hx
    rw [sq, normWeight_mul hl, ← sq, normWeight_sq hx]
  have ht : Tendsto (fun b => b / a) (𝓝 a) (𝓝 1) := by
    simpa [div_self ha] using (continuousAt_id.div_const a : ContinuousAt (fun b => b / a) a).tendsto
  filter_upwards [ht.eventually h] with b hb
  calc
    _ = normWeight d (b / a * a) := by rw [div_mul_cancel₀ _ ha]
    _ = _ := by rw [normWeight_mul hl, hb, one_mul]

/-- Trace discriminant of the norm-one element, written in torus coordinates. -/
def torusDiscriminant (z : Torus d) : F := 4 * d * z.val.val.im ^ 2

omit [Fact (¬ IsSquare d)] [ProperSpace F] [CharZero F] in
theorem torusDiscriminant_continuous (d : F) : Continuous (torusDiscriminant (d := d)) :=
  continuous_const.mul ((torus_im_continuous d).pow 2)

omit [ProperSpace F] in
theorem torusDiscriminant_ne_zero (hz : z.val.val.im ≠ 0) : torusDiscriminant z ≠ 0 := by
  have hd : d ≠ 0 := by
    intro he
    exact (Fact.out : ¬ IsSquare d) (he.symm ▸ IsSquare.zero)
  exact mul_ne_zero (mul_ne_zero (by norm_num) hd) (pow_ne_zero _ hz)

omit [Fact (¬ IsSquare d)] [ProperSpace F] [CharZero F] in
theorem regular_eventually (hz : z.val.val.im ≠ 0) : ∀ᶠ w in 𝓝 z, w.val.val.im ≠ 0 :=
  (torus_im_continuous d).continuousAt.eventually (eventually_ne_nhds hz)

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] [MeasurableSpace (Torus d)]
  (μ : Measure (SL(2, F))) (dt : Measure (Torus d)) {f : SL(2, F) → ℂ} (L : ℂ) (t : Fˣ)

omit [BorelSpace (SL(2, F))] [ProperSpace F] [CharZero F] in
theorem regularTransfer_expand (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (hz : z.val.val.im ≠ 0) :
    regularTransfer μ dt f v L t u z = normWeight d (t : F) *
      (L * normWeight d z.val.val.im * (Real.sqrt (v (torusDiscriminant z)) : ℂ) *
      (groupOrbit μ f (orbitRep z u false) / (dt.real Set.univ : ℂ) -
       groupOrbit μ f (orbitRep z u true) / (dt.real Set.univ : ℂ))) := by
  have hm (i : Bool) : Matches z (orbitRep z u i) := ⟨hz, orbitRep_trace z u i⟩
  have he : Matches z (embed d z) := ⟨hz, rfl⟩
  rw [regularTransfer, ite_eq_left hz, Fintype.sum_bool, factor, factor,
    ite_eq_left (hm true), ite_eq_left (hm false), orbitRep_sign hl hz hu,
    orbitRep_sign hl hz hu, baseFactor, rootFactor, he.trace_sq_sub_four]
  simp only [torusDiscriminant, Bool.false_eq_true, ↓reduceIte]
  ring

theorem regularTransfer_continuousAt [IsFiniteMeasureOnCompacts μ] (hv : Continuous v)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hz : z.val.val.im ≠ 0)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousAt (regularTransfer μ dt f v L t u) z := by
  have hk := (torus_im_continuous d).continuousAt.eventually (normWeight_eventually_eq hl hz)
  have hr := (Complex.continuous_ofReal.comp
    (Real.continuous_sqrt.comp (hv.comp (torusDiscriminant_continuous d)))).continuousAt (x := z)
  have hg := ((groupOrbit_continuousAt μ hz u false hf hc).div_const (dt.real Set.univ : ℂ)).sub
    ((groupOrbit_continuousAt μ hz u true hf hc).div_const (dt.real Set.univ : ℂ))
  apply (continuousAt_const (y := normWeight d (t : F)) |>.mul
    (((continuousAt_const (y := L * normWeight d z.val.val.im)).mul hr).mul hg)).congr_of_eventuallyEq
  filter_upwards [regular_eventually hz, hk] with w hw hw'
  rw [regularTransfer_expand μ dt L t hl hu hw, hw']
  rfl

omit [BorelSpace (SL(2, F))] in
theorem regularTransfer_eventually_eq (hv : Continuous v) (hna : IsNonarchimedean v)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (hz : z.val.val.im ≠ 0)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∀ᶠ w in 𝓝 z, regularTransfer μ dt f v L t u w = regularTransfer μ dt f v L t u z := by
  have hk := (torus_im_continuous d).continuousAt.eventually (normWeight_eventually_eq hl hz)
  have hr := (torusDiscriminant_continuous d).continuousAt.eventually
    (absoluteValue_eventually_eq hv hna (torusDiscriminant_ne_zero hz))
  filter_upwards [regular_eventually hz, hk, hr, groupOrbit_eventually_eq μ hz u false hf hc,
    groupOrbit_eventually_eq μ hz u true hf hc] with w hw hw' hw'' he he'
  rw [regularTransfer_expand μ dt L t hl hu hw, regularTransfer_expand μ dt L t hl hu hz,
    hw', hw'', he, he']

end Langlands.Endoscopy.EllipticSL2
