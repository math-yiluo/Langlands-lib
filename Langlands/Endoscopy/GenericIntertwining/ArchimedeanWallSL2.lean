import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCotangent
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitHeight

/-! # Opposite real cotangent charts from a split root homomorphism -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence
open Langlands.Archimedean.RealSwapLandingRankOne RealKernel
open _root_.MeasureTheory Set
open scoped Real Matrix

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart} {F : Type*} [RCLike F]

/-- A split rank-one homomorphism with compatible compact group, root subgroups
and positive diagonal. The two parabolics have the identity representative. -/
structure RootMap (w : WeylLift P Q) (H : P.splitPart) (ι : SL2.G F →ₜ* G) : Prop where
  rep : w.rep = 1
  compact : ∀ k : SL2.G F, k.valᴴ * k.val = 1 → ι k ∈ R.maximalCompact
  upper : ∀ x, ι (sl2Upper x) ∈ P.nilradicalSubgroup
  lower : ∀ x, ι (sl2Lower x) ∈ Q.nilradicalSubgroup
  diagonal : ∀ t, ι (sl2Diag (splitScale F t)) = P.splitPartExp (t • H)

namespace RootMap

section Field

variable {ι : SL2.G F →ₜ* G} (h : RootMap w H ι)

def lowerRoot (x : F) : radical Q :=
  ⟨ι (sl2Lower x), by rw [radical, Q.coverN_id]; exact h.lower x⟩

def upperRoot (x : F) : radical P :=
  ⟨ι (sl2Upper x), by rw [radical, P.coverN_id]; exact h.upper x⟩

def forward (x : F) : w.domain := Quotient.mk _ (h.lowerRoot x)

def backward (x : F) : w.inverseLift.domain := Quotient.mk _ (h.upperRoot (-x))

theorem continuous_forward : Continuous h.forward := by
  have hc : Continuous (fun x : F => (sl2Lower x : SL2.G F)) := by
    refine Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [sl2Lower] <;> fun_prop
  exact continuous_quotient_mk'.comp ((ι.continuous.comp hc).subtype_mk _)

theorem continuous_backward : Continuous h.backward :=
  continuous_quotient_mk'.comp
    ((ι.continuous.comp (SL2.continuous_sl2Upper.comp continuous_neg)).subtype_mk _)

include h in
theorem cover (t : ℝ) : ι (sl2Diag (splitScale F t)) = P.coverA (MonoidHom.id G) (t • H) := by
  rw [h.diagonal, P.coverA_id, P.coe_splitPartExp]

include h in
theorem cover_opposite (t : ℝ) : ι (sl2Diag (splitScale F (-t))) =
    Q.coverA (MonoidHom.id G) (t • -w.split.symm H) := by
  rw [h.cover, neg_smul, ← w.split.apply_symm_apply H, ← map_smul, ← map_neg, w.conjA,
    h.rep, inv_one, one_mul, mul_one, smul_neg, LinearEquiv.symm_apply_apply]

end Field

/-- The common rotation for the two real charts. -/
def rot (t : ℝ) : SL2.G ℝ :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    simp [Matrix.det_fin_two, ← sq, Real.cos_sq_add_sin_sq]⟩

theorem rot_unitary (t : ℝ) : (rot t).valᴴ * (rot t).val = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, ← sq,
      Real.cos_sq_add_sin_sq, Real.sin_sq_add_cos_sq] <;> ring

theorem rot_pi : rot π = sl2Diag (-1 : ℝˣ) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot, sl2Diag]

theorem rot_add (t s : ℝ) : rot (t + s) = rot t * rot s := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

theorem continuous_rot : Continuous rot := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_matrix fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem rot_periodic : Function.Periodic rot (2 * π) := by
  intro t
  apply Subtype.ext
  simp [rot, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem scale (t : ℝ) : (splitScale ℝ t : ℝ) = Real.exp t := rfl

set_option maxHeartbeats 600000 in
theorem lower_inverse {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    (sl2Lower (cotan θ))⁻¹ = rot (θ - π / 2) * sl2Diag (splitScale ℝ (-Real.log (Real.sin θ))) *
      sl2Upper (-(Real.cos θ * Real.sin θ)) := by
  have hs := sin_pos_of_mem_Ioo hθ
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Lower, sl2Upper, sl2Diag, rot, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, scale, Real.exp_neg, Real.exp_log hs, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, cotan] <;> field_simp <;> ring_nf
  all_goals linear_combination -(Real.sin_sq_add_cos_sq θ)

set_option maxHeartbeats 600000 in
theorem upper_inverse {θ : ℝ} (hθ : θ ∈ Ioo 0 π) :
    (sl2Upper (-cotan θ))⁻¹ = rot (θ - π / 2) * sl2Diag (splitScale ℝ (Real.log (Real.sin θ))) *
      sl2Lower (Real.cos θ * Real.sin θ) := by
  have hs := sin_pos_of_mem_Ioo hθ
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Lower, sl2Upper, sl2Diag, rot, Matrix.mul_apply, Fin.sum_univ_two,
      Units.val_inv_eq_inv_val, scale, Real.exp_log hs, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two, cotan] <;> field_simp <;> ring_nf
  all_goals linear_combination -(Real.sin_sq_add_cos_sq θ)

variable {ι : SL2.G ℝ →ₜ* G} (h : RootMap w H ι)

def rotation : Rotation R where
  rot t := ⟨ι (rot t), h.compact _ (rot_unitary t)⟩
  cont := (ι.continuous.comp continuous_rot).subtype_mk _
  add t s := Subtype.ext ((congrArg ι (rot_add t s)).trans (map_mul ι _ _))
  periodic t := Subtype.ext (congrArg ι (rot_periodic t))

theorem halfTurn {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {e : Fin 2}
    (m : P.zeroLeviSubgroup) (hm : ι (sl2Diag (-1 : ℝˣ)) = m)
    (he : ∀ v, σ.action m v = (-1 : ℂ) ^ e.val • v) : h.rotation.HalfTurn σ e := by
  refine ⟨m, (congrArg ι rot_pi).trans hm, ?_⟩
  have hi : m⁻¹ = m := by
    apply Subtype.ext
    rw [Subgroup.coe_inv, ← hm, ← rot_pi]
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← rot_add, ← two_mul, ← zero_add (2 * π), rot_periodic 0]
    have h0 : rot 0 = 1 := by
      apply mul_left_cancel (a := rot 0)
      rw [← rot_add, zero_add, mul_one]
    rw [h0, map_one]
  rw [hi]
  exact he

noncomputable def source [MeasurableSpace w.domain] [BorelSpace w.domain]
    (hρ : P.rho H = 1) : CotangentChart w (volume.map h.forward) h.rotation H where
  coord := h.forward
  measurable := h.continuous_forward.measurable
  volume_eq := rfl
  rho := hρ
  factor θ hθ := by
    refine ⟨h.lowerRoot _, h.upperRoot (-(Real.cos θ * Real.sin θ)), rfl, ?_⟩
    change (ι (sl2Lower (cotan θ)))⁻¹ * w.rep = ι (rot _) * _ * ι (sl2Upper _)
    rw [h.rep, mul_one, ← map_inv, lower_inverse hθ, map_mul, map_mul, h.cover]

noncomputable def target [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    (hρ : Q.rho (-w.split.symm H) = 1) :
    CotangentChart w.inverseLift (volume.map h.backward) h.rotation (-w.split.symm H) where
  coord := h.backward
  measurable := h.continuous_backward.measurable
  volume_eq := rfl
  rho := hρ
  factor θ hθ := by
    refine ⟨h.upperRoot _, h.lowerRoot (Real.cos θ * Real.sin θ), rfl, ?_⟩
    change (ι (sl2Upper (-cotan θ)))⁻¹ * w.rep⁻¹ = ι (rot _) * _ * ι (sl2Lower _)
    rw [h.rep, inv_one, mul_one, ← map_inv, upper_inverse hθ, map_mul, map_mul,
      ← h.cover_opposite, neg_neg]

end RootMap
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
