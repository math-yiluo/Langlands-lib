import Langlands.Covering.KazhdanPatterson.KPArchPolarCorrection

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
open Real Set
namespace Langlands.KazhdanPatterson.KPArchRadial
local notation "G" => (Matrix (Fin 2) (Fin 2) ℝ)ˣ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- Change of sign in the first coordinate. -/
def axisFlip : G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1,0;0,1]
  (by simp [Matrix.det_fin_two])

theorem axisFlip_val : axisFlip.val = !![-1,0;0,1] := rfl

theorem axisFlip_sq : axisFlip ^ 2 = 1 := by
  apply Units.ext
  rw [sq, Units.val_mul, axisFlip_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_axisFlip {r : G} (hr : r ^ 2 = 1) (hd : r.val.det = -1) (ht : r.val.trace = 0) :
    ∃ a : G, a * axisFlip * a⁻¹ = r := by
  have H : ∃ u : M, (r.val * u + u * axisFlip.val).det ≠ 0 := by
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two] at hd
    by_cases he : r.val 0 0 = 1
    · refine ⟨!![0,1;1,0], ?_⟩
      simp [axisFlip_val, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      nlinarith
    · refine ⟨1, ?_⟩
      simp [axisFlip_val, Matrix.det_fin_two]
      intro h
      apply he
      nlinarith
  obtain ⟨u, hu⟩ := H
  let a : G := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hu
  refine ⟨a, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply Units.ext
  have ha : a.val = r.val * u + u * axisFlip.val := rfl
  rw [Units.val_mul, Units.val_mul, ha, add_mul, mul_add, mul_assoc, mul_assoc,
    ← mul_assoc r.val r.val, ← Units.val_mul, ← sq, axisFlip_sq, ← Units.val_mul, ← sq, hr,
    Units.val_one, one_mul, mul_one, add_comm]

theorem reflection_conj {g : G} (hd : g.val.det < 0) : ∃ a : G, a * axisFlip * a⁻¹ = reflection hd := by
  apply conj_axisFlip (correctsTrace_reflection hd).1 (reflectionMatrix_det hd)
  simp [reflection_val, reflectionMatrix, Matrix.trace_fin_two]
  right; ring

variable {E : Type*} [Group E]

/-- Square correction with `z` over minus the identity and `d` over the first-coordinate flip. -/
def polarSign (z d : E) (g : G) : E :=
  if g.val.det < 0 then d ^ 2 else if g.val.trace < 0 then z ^ 2 else 1

namespace PolarSection
variable [TopologicalSpace E] [IsTopologicalGroup E] {p : E →* G}
  (σ : PolarSection p) (hp : IsCoveringMap p) (hs : Function.Surjective p)
  (hc : p.ker ≤ Subgroup.center E) (h₂ : ∀ k : p.ker, k.val ^ 2 = 1)

include hp hs hc h₂ in
theorem lift_square_sign (z d : E) (hz : p z = -1) (hd : p d = axisFlip)
    (e : E) (ht : (p e).val.trace ≠ 0) :
    σ.lift (p e ^ 2) = polarSign z d (p e) * e ^ 2 := by
  unfold polarSign
  rcases (Matrix.GeneralLinearGroup.det_ne_zero (p e)).lt_or_gt with h | h
  · rw [ite_eq_left h]
    obtain ⟨a, ha⟩ := reflection_conj h
    obtain ⟨u, rfl⟩ := hs a
    have hm : CorrectsTrace (p (u * d * u⁻¹)) (p e) := by
      rw [map_mul, map_mul, map_inv, hd, ha]
      exact correctsTrace_reflection h
    have hk : d ^ 2 ∈ p.ker := by rw [MonoidHom.mem_ker, map_pow, hd, axisFlip_sq]
    have he := Subgroup.mem_center_iff.mp (hc hk) u
    rw [σ.lift_sq_corrected hp hc h₂ _ _ hm, conj_pow, he, mul_inv_cancel_right]
  rw [ite_eq_right (not_lt.mpr h.le)]
  rcases ht.lt_or_gt with ht | ht
  · rw [ite_eq_left ht]
    apply σ.lift_sq_corrected hp hc h₂
    rw [hz]
    apply correctsTrace_neg_one h
    rw [realTrace_eq]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (radius_pos _)) ht
  rw [ite_eq_right (not_lt.mpr ht.le), ← one_pow 2]
  apply σ.lift_sq_corrected hp hc h₂
  rw [map_one]
  apply correctsTrace_one h
  rw [realTrace_eq]
  exact mul_pos (inv_pos.mpr (radius_pos _)) ht

end PolarSection
end Langlands.KazhdanPatterson.KPArchRadial
