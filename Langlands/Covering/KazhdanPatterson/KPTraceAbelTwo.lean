import Langlands.Covering.KazhdanPatterson.KPTraceSpinProfile
import Langlands.Covering.KazhdanPatterson.KPTraceRealAbelTransfer

/-! # Principal transfer from a real spin Abel pair in dimension two -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Real GeneralLinear KPArchRadial RealTriangularLift
open Langlands.Archimedean Langlands.Global.RankinSelbergGlobal.RealIwasawa
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped CompactlySupported Matrix.Norms.Operator

local notation "GL" => (Langlands.GeneralLinear 2 ℝ)
local notation "A" => (Fin 2 → ℝ)
local notation "N" => (upperUnipotent 2 ℝ)
local notation "Z" => (UpperEntryPair 2 → ℝ)
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

variable {E : Type} [Group E] [TopologicalSpace E]

namespace RealTriangularLift

private local instance : Unique (UpperEntryPair 2) where
  default := ⟨(0,1), by decide⟩
  uniq := by
    rintro ⟨⟨i,j⟩,h⟩
    change Fin 2 at i j
    change i < j at h
    apply Subtype.ext
    change (i,j) = (0,1)
    exact Prod.ext (show i = 0 by omega) (show j = 1 by omega)

variable (D : RealTriangularLift 2 E)

/-- Rank-two triangular point with upper entry divided by the central radius
equal to `w`. -/
def normalizedEntryTwo (t : A) (w : ℝ) : E :=
  D.entry t (fun _ => detFactor t * w)

theorem detFactor_two (t : A) : detFactor t = √(exp (t 0) * exp (t 1)) := by
  simp [detFactor, Fin.prod_univ_two]

theorem normalizedEntryTwo_proj {t : A} {a b : ℝˣ}
    (ha : exp (t 0) = (a : ℝ)) (hb : exp (t 1) = (b : ℝ)) (w : ℝ) :
    D.proj (D.normalizedEntryTwo t w) = triangle a b w := by
  apply Units.ext
  rw [normalizedEntryTwo, proj_entry, triangle_val, detFactor_two, ← ha, ← hb,
    Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (exp_pos _).le]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realTriangularMatrix]

theorem integral_entry_two (F : E → ℂ) (t : A) :
    (∫ z, F (D.entry t z)) = detFactor t • ∫ w, F (D.normalizedEntryTwo t w) := by
  let e := MeasurableEquiv.piUnique (fun _ : UpperEntryPair 2 => ℝ)
  have he : MeasurePreserving e volume volume := volume_preserving_piUnique _
  rw [← he.symm.integral_comp e.symm.measurableEmbedding (fun z => F (D.entry t z))]
  have hd : 0 < detFactor t := by rw [detFactor_two]; positivity
  let H := fun w : ℝ => F (D.entry t (fun _ => w))
  change (∫ w, H w) = detFactor t • ∫ w : ℝ, H (detFactor t * w)
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hd), smul_inv_smul₀ hd.ne']

end RealTriangularLift

namespace RealSpinCover
variable (C : RealSpinCover 2 E)

private theorem lift_mem_polarDomain (x : A × N) : C.proj (C.lift x) ∈ polarDomain := by
  refine mem_polarDomain_of_trace ((C.mem_positive _).mp (C.lift_mem_positive x)) ?_
  have h : 0 < (C.proj (C.lift x)).val.trace := by
    rw [C.proj_lift, Units.val_mul, torus_val, Matrix.trace_fin_two,
      Matrix.diagonal_mul, Matrix.diagonal_mul, x.2.property.2, x.2.property.2]
    positivity
  rw [realTrace_eq]
  exact lt_trans (by norm_num : (-2 : ℝ) < 0) (mul_pos (inv_pos.mpr (radius_pos _)) h)

theorem lift_eq_principal (σ : PolarSection C.proj) (x : A × N) :
    C.lift x = σ.lift (C.proj (C.lift x)) := by
  let : ContractibleSpace (A × N) := ((Homeomorph.refl (Fin 2 → ℝ)).prodCongr
    (upperEntryCoordinates 2 (K := ℝ))).contractibleSpace
  have hc : Continuous (fun y => σ.lift (C.proj (C.lift y))) :=
    σ.cont.comp_continuous (C.continuous_proj.comp C.continuous_lift) C.lift_mem_polarDomain
  refine congrFun (C.covering.eq_of_comp_eq C.continuous_lift hc ?_ (0,1) ?_) x
  · funext y
    exact (σ.proj _ (C.lift_mem_polarDomain y)).symm
  · simp only [C.lift_one, map_one, σ.one]

variable {C} {f : C_c(GL, ℂ)} {u : E → ℂ}

theorem IsAbelPair.normalized_two (h : C.IsAbelPair f u) (σ : PolarSection C.proj)
    (a b : ℝˣ) (ha : 0 < (a : ℝ)) (hb : 0 < (b : ℝ)) :
    (∫ w, u (σ.lift (triangle (a^2) (b^2) w))) = ∫ w, f (triangle a b w) := by
  let t : A := ![log (a : ℝ), log (b : ℝ)]
  have ha' : exp (t 0) = (a : ℝ) := exp_log ha
  have hb' : exp (t 1) = (b : ℝ) := exp_log hb
  have hl (w : ℝ) : (linear 2).normalizedEntryTwo t w = triangle a b w :=
    (linear 2).normalizedEntryTwo_proj ha' hb' w
  have hr (w : ℝ) : C.normalizedEntryTwo ((2 : ℝ) • t) w = σ.lift (triangle (a^2) (b^2) w) := by
    have ha'' : exp (((2 : ℝ) • t) 0) = ((a ^ 2 : ℝˣ) : ℝ) := by
      rw [Units.val_pow_eq_pow_val, ← ha']; exact congrFun (exp_double t) 0
    have hb'' : exp (((2 : ℝ) • t) 1) = ((b ^ 2 : ℝˣ) : ℝ) := by
      rw [Units.val_pow_eq_pow_val, ← hb']; exact congrFun (exp_double t) 1
    rw [← C.normalizedEntryTwo_proj ha'' hb'' w]
    exact C.lift_eq_principal σ _
  have he := h.2.2.2.2.2 t
  rw [integral_entry_two, integral_entry_two, two_smul, detFactor_add, ← Complex.real_smul,
    smul_smul] at he
  simp only [hl, hr, ← two_smul ℝ] at he
  have hd : 0 < detFactor t := by rw [detFactor_two]; positivity
  exact smul_right_injective ℂ (mul_pos hd hd).ne' he.symm

variable [IsTopologicalGroup E] [T2Space E]

theorem IsAbelPair.principal_two (h : C.IsAbelPair f u) (σ : PolarSection C.proj)
    {x : GL} (hd : 0 < x.val.det) (ht : -2 < realTrace x) :
    u (σ.lift x) = halfTransfer f x := by
  obtain ⟨g,hg,hu⟩ := h.2.2.2.2.1.exists_test h.2.2.1 h.2.2.2.1
  have he {y : GL} (hy : 0 < y.val.det) (hy' : -2 < realTrace y) :
      u (σ.lift y) = spinHalfAngle y • g y := by
    rw [hu, test_apply, C.coefficient_principal σ hy hy', σ.proj y (mem_polarDomain_of_trace hy hy')]
  rw [he hd ht]
  refine spinHalfAngle_eq_halfTransfer_of_triangle f.continuous f.hasCompactSupport
    g.continuous g.hasCompactSupport ?_ ?_ ?_ hd ht
  · intro k l y
    exact (h.2.1 ⟨Unitary.toUnits l, l.property⟩ _).trans (h.1 ⟨Unitary.toUnits k, k.property⟩ y)
  · exact fun k l => hg ⟨Unitary.toUnits k, k.property⟩ ⟨Unitary.toUnits l, l.property⟩
  · intro a b ha hb
    refine Eq.trans ?_ (h.normalized_two σ a b ha hb)
    apply integral_congr_ae
    filter_upwards with w
    refine (he (triangle_sq_mem_polarDomain a b w).1 ?_).symm
    rw [realTrace_triangle_sq rfl]
    linarith [gap_nonneg (log (‖(a : ℝ)‖ / ‖(b : ℝ)‖))]

end RealSpinCover
end Langlands.KazhdanPatterson
