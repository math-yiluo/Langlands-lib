import Langlands.Covering.KazhdanPatterson.KPArchPolarLift

/-! # Transition between opposite real polar charts -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped Classical Matrix.Norms.Operator
open Real Set
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "V" => ℝ × ℝ × ℝ × ℝ

theorem polar_det_neg (g : G) : (-g).val.det = g.val.det := by simp [Matrix.det_neg]

theorem polar_project_neg (g : G) : project (-g) = -project g := by
  apply Units.ext
  simp [project_val, radius, Matrix.det_neg]

theorem realTrace_neg (g : G) : realTrace (-g) = -realTrace g := by
  simp [realTrace, polar_project_neg]
  ring

theorem realSkew_neg (g : G) : realSkew (-g) = -realSkew g := by
  simp [realSkew, polar_project_neg, neg_sub]
  ring

theorem lengthParam_neg (g : G) : lengthParam (-g) = lengthParam g := by
  simp [lengthParam, distanceParam, excess, polar_project_neg]

theorem polar_length_sq {g : G} (hd : 0 < g.val.det) :
    lengthParam g ^ 2 = realTrace g ^ 2 + realSkew g ^ 2 := by
  rw [lengthParam_polar (by rfl) _ (det_project_pos hd), polarLength, sq_sqrt (by positivity)]

theorem polar_mem_of_skew {g : G} (hd : 0 < g.val.det) (hw : realSkew g ≠ 0) :
    g ∈ polarDomain := by
  refine ⟨hd, ?_⟩
  have h := lengthParam_pos g
  by_contra! ht
  nlinarith [polar_length_sq hd, sq_pos_of_ne_zero hw]

/-- Parametrization of the component with positive skew entry in the overlap
of the two opposite polar domains. -/
def polarUpper (u : V) : G := polarChart (u.1, exp u.2.1, u.2.2)

theorem continuous_polarUpper : Continuous polarUpper :=
  continuous_polarChart.comp (by fun_prop : Continuous (fun u : V => (u.1, exp u.2.1, u.2.2)))

theorem polarUpper_pos (u : V) : 0 < (polarUpper u).val.det ∧ 0 < realSkew (polarUpper u) := by
  let x := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (polarBase (exp u.2.1) u.2.2.1 u.2.2.2) (by rw [polarBase_det]; exact one_ne_zero)
  have hx : x.val = polarBase (exp u.2.1) u.2.2.1 u.2.2.2 := rfl
  have h : project (polarUpper u) = x := by
    change project (dilate u.1 x) = x
    rw [project_dilate, project_eq_self (by rw [hx, polarBase_det, norm_one])]
  refine ⟨pos_of_det_project (by rw [h, hx, polarBase_det]), ?_⟩
  rw [realSkew, h, hx]
  change 0 < polarBase (exp u.2.1) u.2.2.1 u.2.2.2 0 1 - polarBase (exp u.2.1) u.2.2.1 u.2.2.2 1 0
  simp [polarBase, polarMatrix]
  have hp : 0 < √(4 + u.2.2.1 ^ 2 + u.2.2.2 ^ 2) * (2 * exp u.2.1) / (1 + exp u.2.1 ^ 2) :=
    by positivity
  linarith

theorem mem_range_polarUpper {g : G} (hd : 0 < g.val.det) (hw : 0 < realSkew g) :
    g ∈ range polarUpper := by
  let u := polarCoord g
  have hg := polar_mem_of_skew hd hw.ne'
  have hu : 0 < u.2.1 := div_pos hw hg.2
  refine ⟨(u.1, log u.2.1, u.2.2), ?_⟩
  simp only [polarUpper, exp_log hu]
  exact polarChart_coord hg

namespace PolarSection
variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} (σ : PolarSection p)

/-- A single lift of minus the identity compares the sections throughout the
positive-skew component. On the opposite component its inverse compares them. -/
theorem exists_overlap (hp : IsCoveringMap p) :
    ∃ z : E, p z = -1 ∧ ∀ g : G, 0 < g.val.det → 0 < realSkew g →
      σ.lift g = σ.lift (-g) * z := by
  have h (u : V) : polarUpper u ∈ polarDomain :=
    polar_mem_of_skew (polarUpper_pos u).1 (polarUpper_pos u).2.ne'
  have h' (u : V) : -polarUpper u ∈ polarDomain :=
    polar_mem_of_skew (by rw [polar_det_neg]; exact (polarUpper_pos u).1)
      (by rw [realSkew_neg]; exact neg_ne_zero.mpr (polarUpper_pos u).2.ne')
  let z := (σ.lift (-polarUpper 0))⁻¹ * σ.lift (polarUpper 0)
  have hz : p z = -1 := by
    unfold z
    rw [map_mul, map_inv, σ.proj _ (h' 0), σ.proj _ (h 0)]
    simp
  have he : (fun u => σ.lift (polarUpper u)) = fun u => σ.lift (-polarUpper u) * z := by
    refine hp.eq_of_comp_eq ?_ ?_ ?_ 0 ?_
    · exact σ.cont.comp_continuous continuous_polarUpper h
    · have hc : Continuous (fun u => -polarUpper u) := by
        simp_rw [← neg_one_mul (polarUpper _)]
        exact continuous_const.mul continuous_polarUpper
      exact (σ.cont.comp_continuous hc h').mul continuous_const
    · funext u
      simp only [Function.comp_apply, map_mul, σ.proj _ (h u), σ.proj _ (h' u), hz]
      simp
    · simp [z]
  refine ⟨z, hz, fun g hd hw => ?_⟩
  obtain ⟨u, rfl⟩ := mem_range_polarUpper hd hw
  exact congrFun he u

end PolarSection
end Langlands.KazhdanPatterson.KPArchRadial
