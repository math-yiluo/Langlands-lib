import Langlands.Endoscopy.Generic.EvenProjection
import Langlands.Endoscopy.Generic.EvenShiftProof

/-! # Polarizing the commutator form by the rational levels -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenShift
open scoped _root_.Matrix
universe v

namespace EvenProjection
variable {F : Type} [Field F] {m : ℕ} {d : Fˣ}

private theorem bracket (z y : lieSpace m d) :
    z.val * y.val - y.val * z.val ∈ lieSpace m d := by
  let B := gram m d
  have hz : z.valᵀ * B = -(B * z.val) := eq_neg_of_add_eq_zero_left z.property
  have hy : y.valᵀ * B = -(B * y.val) := eq_neg_of_add_eq_zero_left y.property
  change (z.val * y.val - y.val * z.val)ᵀ * B + B * (z.val * y.val - y.val * z.val) = 0
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, sub_mul, mul_assoc,
    mul_assoc z.valᵀ, hz, hy, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, hy, hz]
  simp only [neg_mul, neg_neg, mul_sub, mul_assoc, sub_add_sub_cancel, sub_self]

private def project (m : ℕ) (d : Fˣ) : Module.End F (lieSpace m d) where
  toFun z := ⟨Matrix.of fun i j => if level i < level j then z.val i j else 0, by
    rw [EvenShift.mem]
    intro i j
    have h₁ := level_mirror i
    have h₂ := level_mirror j
    have he : level (mirror j) < level (mirror i) ↔ level i < level j := by omega
    simp only [Matrix.of_apply, he]
    split
    · exact (EvenShift.mem _).mp z.property i j
    · simp⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    by_cases h : level i < level j <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    simp [mul_ite]

private theorem adjacent (z y : lieSpace m d) (i : Fin m) :
    ((project m d z).val * y.val - y.val * (project m d z).val) (left i) (next i) =
      (z.val * (y - project m d y).val - (y - project m d y).val * z.val) (left i) (next i) := by
  have hl : level (left i) = i.val := rfl
  simp only [Matrix.sub_apply, Matrix.mul_apply, Submodule.coe_sub, project, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, level_next, hl]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> first | omega | simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> first | omega | simp

end EvenProjection
open EvenProjection

theorem evenProjection : EvenProjectionStatement.{v} := by
  intro F _ _ m d c Y β
  obtain ⟨x, hx, hn, hp, hneg, _, ht, hc, _⟩ := evenShift.{v} F m d
  let B : Y →ₗ[F] Y →ₗ[F] Y := LinearMap.mk₂ F
    (fun z y => (⟨z.val * y.val - y.val * z.val, bracket z y⟩ : Y))
    (by intros; apply Subtype.ext; simp only [Submodule.coe_add, add_mul, mul_add, add_sub_add_comm])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower, smul_mul_assoc,
      mul_smul_comm, smul_sub])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_add, mul_add, add_mul, add_sub_add_comm])
    (by intros; apply Subtype.ext; simp only [Submodule.coe_smul_of_tower, mul_smul_comm,
      smul_mul_assoc, smul_sub])
  let b : Y →+ Y →+ Y := AddMonoidHom.mk' (fun z => (B z).toAddMonoidHom)
    (by intro z y; ext w : 1; exact LinearMap.congr_fun (map_add B z y) w)
  let D := B x
  let q := project m d
  have hq (z : Y) (i j : Index m) :
      (q z).val i j = if level i < level j then z.val i j else 0 := rfl
  have hβ (z : Y) : β x z = (c : F) * ∑ i : Fin m, z.val (left i) (next i) :=
    congrArg (fun r => (c : F) * r) (ht z)
  have hD (z y : Y) : β (D z) y = β x (B z y) := by
    change (c : F) * Matrix.trace ((x.val * z.val - z.val * x.val) * y.val) =
      (c : F) * Matrix.trace (x.val * (z.val * y.val - y.val * z.val))
    rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc x.val,
      mul_assoc z.val, Matrix.trace_mul_comm z.val, mul_assoc]
  refine ⟨x, b, D, q, hx, hn, hp, hneg, fun _ _ => rfl, fun _ => rfl, hq, hβ, hD,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact Subtype.ext (Matrix.ext fun i j => by by_cases h : level i < level j <;> simp [hq, h])
  · intro z y
    have h : B z y = -B y z := Subtype.ext (neg_sub _ _).symm
    rw [hD, hD, h, map_neg]
  · intro z y
    rw [hD, hD, hβ, hβ]
    exact congrArg (fun r => (c : F) * r) (Finset.sum_congr rfl fun i _ => adjacent z y i)
  · intro z hz
    have he : x.val * z.val - z.val * x.val = 0 := congrArg Subtype.val hz
    apply Subtype.ext
    ext i j
    rw [hq]
    split
    · exact hc z (sub_eq_zero.mp he) i j ‹_›
    · rfl
  · intro z hz
    rw [hβ, Finset.sum_eq_zero, mul_zero]
    intro i _
    have h : level (left i) < level (next i) := by rw [level_next]; exact Nat.lt_succ_self _
    have he := hq z (left i) (next i)
    rw [ite_eq_left h, hz] at he
    exact he.symm

end Langlands.Endoscopy.Generic
