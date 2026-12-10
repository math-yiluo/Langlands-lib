import Langlands.Global.SimilitudeCentralLieSplitting
import Langlands.Global.UnitarySimilitudeInnerTwistCovolumeStatement
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Flat.Equalizer

/-! # The trace-orthogonal central splitting of the real skew subspace -/

noncomputable section

open Function Langlands.Algebra
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "BR" => ℝ ⊗[ℚ] B
local notation "C" => Subalgebra.toSubmodule (Subalgebra.center ℚ B)

private local instance : Module ℚ ℝ := Algebra.toModule

/-- The extension of the rational central skew subspace to the real algebra. -/
def realCentralSkew : Submodule ℝ BR :=
  (C ⊓ σ.rationalSkew).baseChange ℝ

private theorem ker_real_baseChange {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module ℚ M] [Module ℚ N] (f : M →ₗ[ℚ] N) :
    LinearMap.ker (f.baseChange ℝ) = (LinearMap.ker f).baseChange ℝ :=
  Module.Flat.ker_lTensor_eq ℝ ℝ f

/-- The extension of the rational skew subspace is the real skew subspace. -/
theorem rationalSkew_baseChange_real :
    σ.rationalSkew.baseChange ℝ = σ.realSkew := by
  rw [rationalSkew, ← ker_real_baseChange, LinearMap.baseChange_add, LinearMap.baseChange_id]
  ext x
  change σ.baseChange ℝ x + x = 0 ↔ σ.baseChange ℝ x = -x
  exact eq_neg_iff_add_eq_zero.symm

private theorem real_baseChange_sup (p q : Submodule ℚ B) :
    (p ⊔ q).baseChange ℝ = p.baseChange ℝ ⊔ q.baseChange ℝ := by
  refine le_antisymm ?_ (sup_le (Submodule.baseChange_mono ℝ le_sup_left)
    (Submodule.baseChange_mono ℝ le_sup_right))
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
  rw [TensorProduct.mk_apply, TensorProduct.tmul_add]
  exact Submodule.mem_sup.mpr ⟨_, Submodule.tmul_mem_baseChange_of_mem 1 hy,
    _, Submodule.tmul_mem_baseChange_of_mem 1 hz, rfl⟩

private theorem disjoint_real_baseChange {p q : Submodule ℚ B} (h : Disjoint p q) :
    Disjoint (p.baseChange ℝ) (q.baseChange ℝ) := by
  have hi : Injective (p.mkQ ∘ₗ q.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.disjoint_iff_comap_eq_bot.mp h.symm
  have hiR : Injective ((p.mkQ ∘ₗ q.subtype).baseChange ℝ) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) _ hi
  rw [LinearMap.baseChange_comp] at hiR
  have hk : LinearMap.ker (p.mkQ.baseChange ℝ) = p.baseChange ℝ := by
    rw [ker_real_baseChange, Submodule.ker_mkQ]
  refine Submodule.disjoint_def.mpr fun x hp hq => ?_
  obtain ⟨y, rfl⟩ := hq
  have hp' : q.subtype.baseChange ℝ y ∈ LinearMap.ker (p.mkQ.baseChange ℝ) :=
    hk.symm ▸ hp
  have hy : (p.mkQ.baseChange ℝ ∘ₗ q.subtype.baseChange ℝ) y = 0 :=
    LinearMap.mem_ker.mp hp'
  rw [show y = 0 from hiR (hy.trans (map_zero _).symm), map_zero]

/-- Twisting the involution preserves the real central skew subspace. -/
theorem realCentralSkew_hermitianTwist (h : Bˣ) (hh : σ (h : B) = h) :
    (σ.hermitianTwist h hh).realCentralSkew = σ.realCentralSkew := by
  simp only [realCentralSkew, σ.rationalCenter_inf_rationalSkew_hermitianTwist h hh]

/-- Each central skew vector commutes with the whole real tensor-product algebra. -/
theorem commute_of_mem_realCentralSkew {z : BR} (hz : z ∈ σ.realCentralSkew) (x : BR) :
    Commute z x := by
  have hc : σ.realCentralSkew ≤ (Subalgebra.center ℝ BR).toSubmodule := by
    rw [realCentralSkew, Submodule.baseChange_eq_span, Submodule.span_le]
    rintro _ ⟨a, ha, rfl⟩
    have ha' : a ∈ Subalgebra.center ℚ B := ha.1
    change (1 : ℝ) ⊗ₜ[ℚ] a ∈ Subalgebra.center ℝ BR
    apply Subalgebra.mem_center_iff.mpr
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul r b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [Subalgebra.mem_center_iff.mp ha' b]
    | add y w hy hw => simp only [add_mul, mul_add, hy, hw]
  have hz' : z ∈ Subalgebra.center ℝ BR := hc hz
  exact (Subalgebra.mem_center_iff.mp hz' x).symm

variable [FiniteDimensional ℚ B]

/-- The central skew subspace is trace-orthogonal to the special unitary Lie subspace. -/
theorem regularTraceForm_realCentralSkew_specialUnitaryLie {x y : BR}
    (hx : x ∈ σ.realCentralSkew) (hy : y ∈ σ.rationalSpecialUnitaryLie.baseChange ℝ) :
    regularTraceForm ℝ BR x y = 0 := by
  rw [realCentralSkew, Submodule.baseChange_eq_span] at hx
  rw [Submodule.baseChange_eq_span] at hy
  refine Submodule.span_induction₂
    (p := fun x y _ _ => regularTraceForm ℝ BR x y = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    simp only [TensorProduct.mk_apply, regularTraceForm_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, regularTrace_one_tmul]
    have h : regularTrace ℚ B (z * w) = 0 := hw.2 z hz.1
    rw [h, map_zero]
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  · intro x y z _ _ _ hy hz
    rw [map_add, hy, hz, add_zero]
  · intro r x y _ _ h
    rw [map_smul, LinearMap.smul_apply, h, smul_zero]
  · intro r x y _ _ h
    rw [map_smul, h, smul_zero]

variable [IsSimpleRing B]

/-- The central and special unitary summands span the real skew subspace. -/
theorem realCentralSkew_sup_specialUnitaryLie :
    σ.realCentralSkew ⊔ σ.rationalSpecialUnitaryLie.baseChange ℝ = σ.realSkew := by
  rw [realCentralSkew, ← real_baseChange_sup, σ.rationalCenter_sup_specialUnitaryLie_eq_rationalSkew,
    σ.rationalSkew_baseChange_real]

/-- The central and special unitary summands of the real skew subspace are disjoint. -/
theorem disjoint_realCentralSkew_specialUnitaryLie :
    Disjoint σ.realCentralSkew (σ.rationalSpecialUnitaryLie.baseChange ℝ) :=
  disjoint_real_baseChange (σ.disjoint_rationalCenter_specialUnitaryLie.mono_left inf_le_left)

/-- Addition identifies the product of the two summands with the real skew subspace. -/
def realSkewSumEquiv :
    (σ.realCentralSkew × σ.rationalSpecialUnitaryLie.baseChange ℝ) ≃ₗ[ℝ] σ.realSkew := by
  let p := σ.realCentralSkew
  let q := σ.rationalSpecialUnitaryLie.baseChange ℝ
  let f := p.subtype.coprod q.subtype
  have hr : LinearMap.range f = σ.realSkew := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
    exact σ.realCentralSkew_sup_specialUnitaryLie
  have hi : Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_coprod_of_disjoint_range,
      Submodule.ker_subtype, Submodule.ker_subtype, Submodule.prod_bot]
    rw [Submodule.range_subtype, Submodule.range_subtype]
    exact σ.disjoint_realCentralSkew_specialUnitaryLie
  refine LinearEquiv.ofBijective
    (f.codRestrict _ fun x => hr ▸ LinearMap.mem_range_self f x) ⟨?_, ?_⟩
  · intro x y h
    exact hi (congrArg Subtype.val h)
  · rintro ⟨y, hy⟩
    rw [← hr] at hy
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩

@[simp]
theorem coe_realSkewSumEquiv
    (z : σ.realCentralSkew × σ.rationalSpecialUnitaryLie.baseChange ℝ) :
    (σ.realSkewSumEquiv z : BR) = (z.1 : BR) + (z.2 : BR) :=
  rfl

end Langlands.Shimura.AlgebraInvolution
