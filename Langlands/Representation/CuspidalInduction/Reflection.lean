import Langlands.Representation.CuspidalInduction.LineApartment
import Mathlib.Analysis.InnerProductSpace.Basic
/-! Normal crossing: a point in the same affine span with the same
distances to all points of the wall is the original point or its mirror.
No assertion about the thickness of the link is used. -/
noncomputable section
namespace CuspidalInduction
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem normal_orthogonal {S : Set E} {y z : E}
    (equal : ‖z‖ = ‖y‖) (normal : ∀ a ∈ S, ⟪y,a⟫ = 0)
    (distances : ∀ a ∈ S, dist z a = dist y a) :
    ∀ a ∈ Submodule.span ℝ S, ⟪y,a⟫ = 0 ∧ ⟪z,a⟫ = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    have e := congrArg (fun r : ℝ => r^2) (distances a h)
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real,equal,normal a h] at e
    exact ⟨normal a h,by linarith⟩
  | zero => simp
  | add a b _ _ ha hb => simp [inner_add_right,ha,hb]
  | smul r a _ ha => simp [real_inner_smul_right,ha]

theorem normal_pair {S : Set E} {y z : E}
    (in_plane : z ∈ Submodule.span ℝ S ⊔ Submodule.span ℝ ({y} : Set E))
    (equal : ‖z‖ = ‖y‖) (normal : ∀ a ∈ S, ⟪y,a⟫ = 0)
    (distances : ∀ a ∈ S, dist z a = dist y a) :
    z = y ∨ z = -y := by
  obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp in_plane
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hb
  obtain ⟨p,q⟩ := normal_orthogonal equal normal distances a ha
  rw [← eq,inner_add_left,real_inner_smul_left,p,mul_zero,add_zero,inner_self_eq_zero] at q
  rw [q,zero_add] at eq
  by_cases zero : y = 0
  · left;simpa [zero] using eq.symm
  have h : |c| = 1 := by
    rw [← eq,norm_smul,Real.norm_eq_abs] at equal
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr zero) (equal.trans (one_mul ‖y‖).symm)
  rcases (abs_eq zero_le_one).mp h with hc|hc
  · left;simpa [hc] using eq.symm
  right;simpa [hc] using eq.symm

theorem wall_reflection {S : Set E} {x y z : E}
    (in_plane : z-x ∈ Submodule.span ℝ ((fun a => a-x) '' S) ⊔
      Submodule.span ℝ ({y-x} : Set E))
    (origin : x ∈ S) (normal : ∀ a ∈ S, ⟪y-x,a-x⟫ = 0)
    (distances : ∀ a ∈ S, dist z a = dist y a) :
    z = y ∨ z = (2:ℝ) • x - y := by
  have h := normal_pair in_plane (by simpa [dist_eq_norm] using distances x origin)
    (by rintro _ ⟨a,ha,rfl⟩;exact normal a ha)
    (by rintro _ ⟨a,ha,rfl⟩;simpa [dist_eq_norm] using distances a ha)
  rcases h with e|e
  · exact Or.inl (sub_left_inj.mp e)
  right
  rw [two_smul]
  suffices z-x = x+x-y-x from sub_left_inj.mp this
  rw [e]
  abel

end CuspidalInduction
