import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelPair
import Langlands.Covering.KazhdanPatterson.KPTraceSpinSymmetry
import Langlands.Covering.KazhdanPatterson.KPTraceCompactTensor
import Langlands.Covering.KazhdanPatterson.KPArchComplexSmoothing

/-! # Self-adjoint spin tests and scaled convolution families -/

noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Analysis Langlands.Hecke Langlands.TraceFormula
open Langlands.GeneralLinear Langlands.Global.RankinSelbergGlobal.RealIwasawa
open Langlands.QuadraticForm.CliffordSpinLift KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped CompactlySupported Matrix.Norms.Operator ComplexConjugate

variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G]

namespace RealSpinCover
variable {C : RealSpinCover m G}
local notation "Q" => (realSpinForm m)
local notation "K" => (C.orthogonal)
local notation "P" => (C.positive)

theorem IsPositiveSpinRadial.const_mul {F : G → ℂ} (h : C.IsPositiveSpinRadial F) (c : ℂ) :
    C.IsPositiveSpinRadial (fun g => c * F g) := by
  refine ⟨⟨?_,fun s g => congrArg (c * ·) (h.radial.rotate s g),
    fun i d hd g => congrArg (c * ·) (h.radial.reflect i d hd g)⟩,?_⟩
  · intro g s
    refine (congrArg (c * ·) (h.radial.spin g s)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_smul_comm _ _ _)
  · intro g hg
    rw [h.vanish g hg,mul_zero]

theorem IsPositiveSpinRadial.scalar {F : G → ℂ} (h : C.IsPositiveSpinRadial F)
    (z : rootsOfUnity 2 ℝ) (g : G) :
    F (C.j (realCliffordSpinScalar m z) * g) = ((z : ℝˣ) : ℝ) • F g := by
  have he : (unit Q (realCliffordSpinScalar m z) : CliffordAlgebra Q) =
      ((z : ℝˣ) : ℝ) • (unit Q 1 : CliffordAlgebra Q) := by
    rw [realCliffordSpinScalar, unit_scalar, map_one, Units.val_one, Algebra.smul_def, mul_one]
  simpa only [map_one,one_mul] using (h.radial.spin g).smul_of_unit he

variable (C) [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem inv_diagonal (t : Fin m → ℝ) : (C.lift (t,1))⁻¹ = C.lift (-t,1) := by
  have he (s : Fin m → ℝ) : conjTorus s 1 = 1 := by
    apply Subtype.ext
    change torus s * 1 * torus (-s) = 1
    rw [mul_one,Langlands.Global.RankinSelbergGlobal.RealIwasawa.torus_neg,mul_inv_cancel]
  apply inv_eq_of_mul_eq_one_right
  rw [C.lift_mul,add_neg_cancel,he,one_mul,C.lift_one]

variable [NeZero m]

theorem IsPositiveSpinRadial.inv_of_diagonal {C : RealSpinCover m G} {F : G → ℂ}
    (h : C.IsPositiveSpinRadial F) (hd : ∀ t, F (C.lift (-t,1)) = F (C.lift (t,1)))
    (g : G) : F g⁻¹ = F g := by
  by_cases hp : g ∈ C.positive
  · obtain ⟨k,hk,_,⟨t,rfl⟩,l,hl,rfl,hkl⟩ := C.cartan g
    have ho := C.orthogonal.mul_mem hl hk
    have he := C.orthogonal_positive ho ((C.positive_mul_comm k l).mp (hkl hp))
    rw [_root_.mul_inv_rev, _root_.mul_inv_rev, C.inv_diagonal,
      ← mul_assoc l⁻¹, ← C.radial_orthogonal h.radial (C.orthogonal.inv_mem hk),
      ← C.radial_orthogonal h.radial hl, ← mul_assoc, ← mul_assoc, ← _root_.mul_inv_rev,
      ← he, ← map_inv, h.radial.diagonal C.reflections, h.radial.diagonal C.reflections,
      realSpinTrace_inv,hd]
  · rw [h.vanish _ (mt C.positive.inv_mem_iff.mp hp),h.vanish _ hp]

theorem IsPositiveSpinRadial.symmetry {C : RealSpinCover m G} {F : G → ℂ}
    (h : C.IsPositiveSpinRadial F) : HasCompactSymmetry F := by
  let := Fintype.ofFinite C.signs
  exact ⟨_,_,_,_,_,_,h.compactSymmetry⟩

variable [T2Space G]

theorem test_realTarget_selfAdjoint (c : ℝ) (g : G) :
    C.test (realTarget m c) g⁻¹ = conj (C.test (realTarget m c) g) := by
  have h := C.isPositiveSpinRadial_test _ (realTarget_left c) (realTarget_right c)
  have hd (t : Fin m → ℝ) : C.test (realTarget m c) (C.lift (-t,1)) =
      C.test (realTarget m c) (C.lift (t,1)) := by
    rw [C.test_apply,C.test_apply,C.coefficient_of_mem (C.lift_mem_positive _),
      C.coefficient_of_mem (C.lift_mem_positive _),C.spin_diagonal,C.spin_diagonal,
      ← C.inv_diagonal,map_inv,realTarget_inv]
  have hc : conj (realTarget m c (C.proj g)) = realTarget m c (C.proj g) :=
    Complex.conj_eq_iff_im.mpr (radialCutoff_nonneg 1 c (complexifyRealGL (C.proj g)).isUnit).2
  rw [h.inv_of_diagonal hd,C.test_apply,Complex.real_smul,map_mul,Complex.conj_ofReal,hc]

variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [ν.IsHaarMeasure]

/-- The power with `n+1` factors and a factor `a` for each convolution. -/
def spinPower (a c : ℝ) (n : ℕ) (g : G) : ℂ :=
  (a : ℂ)^n * compactlySupportedMulConvolutionPowers ν (C.test (realTarget m c)) n g

theorem spinPower_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    IsScaledPowerFamily ν (C.spinPower ν a c) a⁻¹ := by
  let f := C.test (realTarget m c)
  have h : C.spinPower ν a c 0 = f := funext fun g => by
    rw [spinPower,pow_zero,one_mul]; rfl
  refine ⟨inv_pos.mpr ha,h.symm ▸ f.continuous,h.symm ▸ f.hasCompactSupport,?_,?_⟩
  · rw [h]; exact C.test_realTarget_selfAdjoint c
  intro n
  have he : positiveConvolutionPower ν f n = compactlySupportedMulConvolutionPowers ν f n := by
    induction n with
    | zero => rw [positiveConvolutionPower_zero]; rfl
    | succ n ih => rw [positiveConvolutionPower_succ ν (f := ⇑f) f.continuous f.hasCompactSupport, ih]; rfl
  rw [h,he]
  funext g
  rw [Pi.smul_apply,smul_eq_mul,spinPower,Complex.ofReal_inv,inv_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')),one_mul]

omit [NeZero m] in
theorem spinPower_radial [ν.IsMulRightInvariant] (a c : ℝ) (n : ℕ) :
    C.IsPositiveSpinRadial (C.spinPower ν a c n) :=
  ((C.isPositiveSpinRadial_test _ (realTarget_left c) (realTarget_right c)).powers ν n).const_mul _

variable [MeasurableSpace (upperUnipotent m ℝ)] [BorelSpace (upperUnipotent m ℝ)]
  [MeasurableSpace (Langlands.GeneralLinear m ℝ)] [BorelSpace (Langlands.GeneralLinear m ℝ)]

open RealTriangularLift in
omit [NeZero m] in
theorem exists_abel_spinPower [ν.IsMulRightInvariant] (μ : Measure (Langlands.GeneralLinear m ℝ))
    [μ.IsHaarMeasure] : ∃ a : ℝ, 0 < a ∧ ∀ (c : ℝ) (n : ℕ) (t : Fin m → ℝ),
      (detFactor t : ℂ) * (linear m).abel realUnipotentVolume
        (compactlySupportedMulConvolutionPowers μ (realSource m c) n) t =
      C.abel realUnipotentVolume (C.spinPower ν a c n) ((2 : ℝ) • t) := by
  obtain ⟨a,ha,h⟩ := C.exists_abel_realPair_powers μ ν
  refine ⟨a,ha,fun c n t => ?_⟩
  rw [h,abel,abel,RealTriangularLift.average,RealTriangularLift.average]
  simp only [spinPower,integral_const_mul,mul_left_comm]

end RealSpinCover
end Langlands.KazhdanPatterson
