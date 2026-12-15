import Langlands.Analysis.HeightShiftAtom
import Langlands.Global.GeneralLinearResidualIntervalParameters
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The exponents of a packet on an interval centre space -/

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Langlands.Analysis
open scoped ComplexConjugate
namespace Langlands.Global.GeneralLinearResidual

/-- Group the `r` block indices into nonempty ordered intervals, with one
positive rank per interval and a specified assignment of slots to blocks. -/
structure HeightIntervalChart (r : ℕ) where
  k : ℕ
  hk : 0 < k
  m : Fin k → ℕ
  d : Fin k → ℕ
  hm : ∀ i, 0 < m i
  hd : ∀ i, 0 < d i
  slots : Fin r ≃ (Σ i, Fin (m i))

namespace HeightIntervalChart

variable {r : ℕ} (C : HeightIntervalChart r)

abbrev Centre := IntervalCentreSpace C.m C.d

/-- Pull the centred interval tuples back to the original block order. -/
def parameter (x : C.Centre) (a : Fin r) : ℂ :=
  ⟨intervalExponent (C.m (C.slots a).1) (C.slots a).2, x.val (C.slots a).1⟩

theorem continuous_parameter : Continuous C.parameter := by
  refine continuous_pi fun i => ?_
  simp only [parameter, ← Complex.re_add_im (Complex.mk _ _)]
  exact continuous_const.add ((Complex.continuous_ofReal.comp
    ((continuous_apply (C.slots i).1).comp continuous_subtype_val)).mul continuous_const)

theorem parameter_injective : Function.Injective C.parameter := by
  intro x y he
  apply Subtype.ext
  funext i
  let j : Σ i, Fin (C.m i) := ⟨i, ⟨0, C.hm i⟩⟩
  have h := congrArg Complex.im (congrFun he (C.slots.symm j))
  change x.val (C.slots (C.slots.symm j)).1 = y.val (C.slots (C.slots.symm j)).1 at h
  simpa only [Equiv.apply_symm_apply, j] using h

theorem exists_parameter_reflection : ∃ e : Equiv.Perm (Fin r), ∀ (x : C.Centre) i,
    C.parameter x (e i) = -conj (C.parameter x i) := by
  let e := Equiv.sigmaCongrRight (fun i : Fin C.k => @Fin.revPerm (C.m i))
  refine ⟨(C.slots.trans e).trans C.slots.symm, fun x i => ?_⟩
  have hrev (m : ℕ) (j : Fin m) : intervalExponent m j.rev = -intervalExponent m j := by
    have h : (j.rev : ℕ) + (j : ℕ) + 1 = m := by rw [Fin.val_rev]; omega
    have hreal : (j.rev : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h
    unfold intervalExponent
    linarith
  let f (p : Σ i, Fin (C.m i)) : ℂ := ⟨intervalExponent (C.m p.1) p.2, x.val p.1⟩
  change f (C.slots (C.slots.symm (e (C.slots i)))) = -conj (f (C.slots i))
  rw [Equiv.apply_symm_apply]
  apply Complex.ext
  · exact hrev _ _
  · simp [e, f]

theorem parameter_reflection (x : C.Centre) : HasHeightReflection (C.parameter x) := by
  obtain ⟨e, he⟩ := C.exists_parameter_reflection
  exact ⟨e, he x⟩

theorem parameter_re_bound (x : C.Centre) (a : Fin r) : |(C.parameter x a).re| ≤ (r : ℝ) := by
  have hm (i : Fin C.k) : C.m i ≤ r := by
    have he := Fintype.card_le_of_injective (fun j : Fin (C.m i) => C.slots.symm ⟨i, j⟩)
      (fun j l h => by simpa using C.slots.symm.injective h)
    simpa using he
  let i := (C.slots a).1
  let j := (C.slots a).2
  have h₁ : (j.val : ℝ) < C.m i := by exact_mod_cast j.isLt
  have h₂ : (C.m i : ℝ) ≤ r := by exact_mod_cast hm i
  have h₃ : 1 ≤ (C.m i : ℝ) := by exact_mod_cast C.hm i
  change |intervalExponent (C.m i) j| ≤ _
  unfold intervalExponent
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]

/-- An absolutely continuous distribution on a positive-dimensional centre space
has no atoms after passage to block exponents. -/
theorem map_singleton_eq_zero (hk : 1 < C.k) {ν : Measure C.Centre}
    (hν : ν ≪ addHaar) (z : Fin r → ℂ) : ν.map C.parameter {z} = 0 := by
  have hdim : 0 < Module.finrank ℝ C.Centre := by
    rw [finrank_intervalCentreSpace C.m C.d C.hk C.hm C.hd]
    omega
  obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hdim
  let _ : Nontrivial C.Centre := ⟨x, 0, hx⟩
  rw [Measure.map_apply C.continuous_parameter.measurable (measurableSet_singleton _)]
  apply hν
  apply Set.Subsingleton.measure_zero
  intro a ha b hb
  exact C.parameter_injective ((show C.parameter a = z from ha).trans
    (show C.parameter b = z from hb).symm)

/-- A single interval has no free centre and gives the full sequence of real offsets. -/
theorem parameter_one (hk : C.k = 1) (x : C.Centre) :
    ∃ e : Equiv.Perm (Fin r), ∀ i, C.parameter x i = (intervalExponent r (e i) : ℂ) := by
  obtain ⟨k, hk', m, d, hm, hd, slots⟩ := C
  change k = 1 at hk
  subst k
  let e := slots.trans (Equiv.uniqueSigma (fun i => Fin (m i)))
  have hlen : r = m default := by simpa using Fintype.card_congr e
  subst r
  refine ⟨e, fun i => ?_⟩
  let t := intervalParameterSliceEquiv m d hm x
  have h := eq_intervalExponent_of_subsingleton hm
    ((subsingleton_intervalParameterSlice_iff m d hk' hm hd).mpr rfl) t
  change t.val (slots i).1 (slots i).2 =
    (intervalExponent _ (Equiv.uniqueSigma (fun i : Fin 1 => Fin (m i)) (slots i)) : ℂ)
  generalize slots i = p
  obtain ⟨j, l⟩ := p
  have hj : j = default := Subsingleton.elim _ _
  subst j
  exact h _ l

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
