import Langlands.Global.SpecialUnitaryMarsComparison
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Compactifying real modulations of a fiber series -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set

namespace Langlands.Global.WeilSiegel

variable {I A : Type*} [AddCommGroup A] (χ : I → AddChar A Circle)

/-- The simultaneous values of a family of characters. -/
def modulationMap : A →+ (I → Additive Circle) :=
  AddMonoidHom.pi fun i => (χ i).toAddMonoidHom

/-- Compact parameter group obtained by closing the simultaneous character image. -/
def modulationGroup : AddSubgroup (I → Additive Circle) :=
  (modulationMap χ).range.topologicalClosure

instance : CompactSpace (modulationGroup χ) :=
  isCompact_iff_compactSpace.mp (AddSubgroup.isClosed_topologicalClosure _).isCompact

/-- Coordinate projection as a character of the compact group. -/
def modulationChar (i : I) : AddChar (modulationGroup χ) Circle where
  toFun x := (x.val i).toMul
  map_zero_eq_one' := rfl
  map_add_eq_mul' _ _ := rfl

theorem modulationChar_injective (hinj : Function.Injective χ) :
    Function.Injective (modulationChar χ) := by
  intro i j h
  apply hinj
  apply DFunLike.ext
  intro a
  let x : modulationGroup χ := ⟨modulationMap χ a,
    AddSubgroup.le_topologicalClosure _ ⟨a, rfl⟩⟩
  exact DFunLike.congr_fun h x

theorem continuous_modulationChar (i : I) :
    Continuous fun x => (modulationChar χ i x : ℂ) := by
  exact continuous_subtype_val.comp (show Continuous (fun x : modulationGroup χ =>
    (x.val i).toMul) from (continuous_apply i).comp continuous_subtype_val)

theorem fiberSeries_bound_modulationGroup (c : I → ℂ) (hc : Summable fun i => ‖c i‖)
    {M : ℝ} (hM : ∀ a, ‖fiberSeries χ c a‖ ≤ M) :
    ∀ x, ‖fiberSeries (modulationChar χ) c x‖ ≤ M := by
  let f := fun x : I → Additive Circle => ∑' i, c i * ((x i).toMul : ℂ)
  have hf : Continuous f := by
    refine continuous_tsum (fun i => continuous_const.mul ?_) hc (by simp)
    exact continuous_subtype_val.comp (show Continuous (fun x : I → Additive Circle =>
      (x i).toMul) from continuous_apply i)
  have hh : (modulationMap χ).range.carrier ⊆ {x | ‖f x‖ ≤ M} := by
    rintro _ ⟨a, rfl⟩
    exact hM a
  intro x
  exact closure_minimal hh (isClosed_le hf.norm continuous_const) x.property

variable [Countable I]

theorem norm_coeff_le_of_modulation (hinj : Function.Injective χ)
    (c : I → ℂ) (hc : Summable fun i => ‖c i‖) (i : I)
    {M : ℝ} (hM : ∀ a, ‖fiberSeries χ c a‖ ≤ M) : ‖c i‖ ≤ M := by
  let : MeasurableSpace (modulationGroup χ) := borel _
  let : BorelSpace (modulationGroup χ) := ⟨rfl⟩
  let μ : Measure (modulationGroup χ) := addHaarMeasure ⊤
  let : IsProbabilityMeasure μ := ⟨addHaarMeasure_self⟩
  exact norm_coeff_le μ _ (modulationChar_injective χ hinj)
    (fun j => (continuous_modulationChar χ j).measurable) c hc i
    (fiberSeries_bound_modulationGroup χ c hc hM)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The modulation indexed by a level `x` of a real vector space. -/
def realModulation (x : V) : AddChar (Dual ℝ V) Circle :=
  Real.probChar.compAddMonoidHom (Module.Dual.eval ℝ V x).toAddMonoidHom

omit [Countable I] in
theorem realModulation_injective : Function.Injective (realModulation (V := V)) := by
  intro x y heq
  apply sub_eq_zero.mp
  rw [← forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  by_contra hn
  let ψ := (Real.pi / φ (x - y)) • φ
  have h : Real.probChar (ψ x) = Real.probChar (ψ y) := DFunLike.congr_fun heq ψ
  have hπ : ψ (x - y) = Real.pi := div_mul_cancel₀ _ hn
  apply Circle.exp_pi_ne_one
  rw [← hπ, ← Real.probChar_apply', map_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, h,
    ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

/-- Real modulations already suffice to bound every coefficient when the
rational levels map injectively into the real space. -/
theorem norm_coeff_le_of_realModulation (e : I → V) (he : Function.Injective e)
    (c : I → ℂ) (hc : Summable fun i => ‖c i‖) (i : I)
    {M : ℝ} (hM : ∀ a, ‖fiberSeries (realModulation ∘ e) c a‖ ≤ M) : ‖c i‖ ≤ M :=
  norm_coeff_le_of_modulation _ (realModulation_injective.comp he) c hc i hM

end Langlands.Global.WeilSiegel
