import Langlands.Endoscopy.Generic.MatrixLowerRank
import Langlands.Endoscopy.Generic.SplitLowerRankProof

/-! # Diagonal entries and one more adjoint weight vector -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing
namespace MatrixLowerRank
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

private def insert (i j : ι) : (ι → F) × F →ₗ[F] Matrix ι ι F where
  toFun p := diagonal p.1 + single i j p.2
  map_add' p q := by simp [diagonal_add, single_add, add_add_add_comm]
  map_smul' a p := by simp [diagonal_smul, smul_add, smul_single]

omit [Fintype ι] in
private theorem inj (i j : ι) (hij : i ≠ j) : Function.Injective (insert (F := F) i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v,c⟩ h
  change diagonal v + single i j c = 0 at h
  have hc := congrArg (fun A => A i j) h
  simp [diagonal_apply_ne v hij] at hc
  subst c
  apply Prod.mk_eq_zero.mpr
  refine ⟨?_,rfl⟩
  ext a
  simpa using congrArg (fun A => A a a) h

private theorem many (h : Matrix ι ι F) (P : (Matrix ι ι F)ˣ) (w : ι → ℤ)
    (hp : h * P.val = P.val * diagonal (fun i => (w i : F)))
    (i j : ι) (hij : i ≠ j) (hs : w i - w j = 0 ∨ w i - w j = 1) :
    let W := fun r : ℤ => (LieAlgebra.ad F _ h).eigenspace (r : F)
    Fintype.card ι + 1 ≤ finrank F (W 0 ⊔ W 1 : Submodule F (Matrix ι ι F)) := by
  intro W
  let D := diagonal (fun i => (w i : F))
  let T := (LinearMap.mulRight F (P⁻¹).val).comp (LinearMap.mulLeft F P.val)
  have hi : Function.Injective T := by
    intro x y hxy
    exact P.isUnit.mul_right_inj.mp ((P⁻¹).isUnit.mul_left_inj.mp hxy)
  have hw (X : Matrix ι ι F) (r : ℤ) (hx : D * X - X * D = (r : F) • X) : T X ∈ W r := by
    apply Module.End.mem_eigenspace_iff.mpr
    change h * (P.val * X * (P⁻¹).val) - P.val * X * (P⁻¹).val * h =
      (r : F) • (P.val * X * (P⁻¹).val)
    apply P.isUnit.mul_left_inj.mp
    rw [sub_mul, mul_assoc h, mul_assoc _ h, hp, ← mul_assoc _ P.val D,
      smul_mul_assoc, Units.inv_mul_cancel_right, ← mul_assoc h, hp]
    simpa only [D, mul_sub, mul_smul_comm, mul_assoc] using congrArg (P.val * ·) hx
  let S := W 0 ⊔ W 1
  have hm (p : (ι → F) × F) : T (insert i j p) ∈ S := by
    change T (diagonal p.1 + single i j p.2) ∈ S
    rw [map_add]
    apply Submodule.add_mem _ (Submodule.mem_sup_left (hw _ 0 ?_))
    · have hm' : T (single i j p.2) ∈ W (w i - w j) := by
        apply hw
        ext a b
        simp only [D, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
          smul_eq_mul, Int.cast_sub]
        rw [mul_comm (single i j p.2 a b), ← sub_mul]
        by_cases h' : i = a ∧ j = b
        · rw [h'.1,h'.2]
        simp [h']
      rcases hs with e|e <;> rw [e] at hm'
      · exact Submodule.mem_sup_left hm'
      · exact Submodule.mem_sup_right hm'
    · simp [D, diagonal_mul_diagonal, mul_comm]
  have hi' : Function.Injective ((T.comp (insert i j)).codRestrict S hm) := by
    intro a b he
    exact inj i j hij (hi (congrArg Subtype.val he))
  simpa [finrank_prod, S] using LinearMap.finrank_le_finrank_of_injective hi'

end MatrixLowerRank

theorem matrixLowerRank : MatrixLowerRankStatement := by
  intro F _ _ ι _ _ x h f k hk hpow hxf hhx hhf
  have hx : IsNilpotent x := ⟨k,hpow⟩
  have hn : 1 < finrank F (LinearMap.ker x.mulVecLin) := by
    apply SplitLowerRank.large_kernel x.mulVecLin k (by simpa using hk)
    change Matrix.toLinAlgEquiv' x ^ k = 0
    rw [← map_pow,hpow,map_zero]
  obtain ⟨P,w,hp,_,a,b,hab,ha,hb⟩ := SkewRank.diagonalize x h f hx hxf hhx hhf hn
  let D := LieAlgebra.ad F (Matrix ι ι F)
  let W := fun r : ℤ => (D h).eigenspace (r : F)
  have hlow : Fintype.card ι + 1 ≤ finrank F (W 0 ⊔ W 1 : Submodule F (Matrix ι ι F)) := by
    by_cases hge : w b ≤ w a
    · exact MatrixLowerRank.many h P w hp a b hab (by omega)
    · exact MatrixLowerRank.many h P w hp b a hab.symm (by omega)
  have h₁ : D x * D f - D f * D x = D h := by
    rw [← Ring.lie_def, ← D.map_lie, Ring.lie_def, hxf]
  have h₂ : D h * D x - D x * D h = (2 : F) • D x := by
    rw [← Ring.lie_def, ← D.map_lie, Ring.lie_def, hhx, map_smul]
  have h₃ : D h * D f - D f * D h = -((2 : F) • D f) := by
    rw [← Ring.lie_def, ← D.map_lie, Ring.lie_def, hhf, map_neg, map_smul]
  have hker : finrank F (LinearMap.ker (D x)) = finrank F (W 0) + finrank F (W 1) :=
    sl2Kernel (D x) (D h) (D f) (LieAlgebra.ad_nilpotent_of_nilpotent hx) h₁ h₂ h₃
  have hd := (W 0).finrank_sup_add_finrank_inf_eq (W 1)
  have hr := (D x).finrank_range_add_finrank_ker
  rw [finrank_matrix, finrank_self, mul_one] at hr
  change finrank F (LinearMap.range (D x)) < _
  rw [Nat.mul_sub, Nat.mul_one]
  omega

end Langlands.Endoscopy.Generic
