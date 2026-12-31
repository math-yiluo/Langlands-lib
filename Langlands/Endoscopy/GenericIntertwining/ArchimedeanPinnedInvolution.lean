import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLPositions

/-! # Signed conjugate inverse transpose on a complete linear flag -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura SmoothModel
open scoped _root_.Matrix
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

variable {n : ℕ} {K : Type} [RCLike K] (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ)

namespace LinearPinning

/-- Reversal of rows and columns after conjugate transpose, with alternating signs. -/
def adjoint (n : ℕ) (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ) :
    AlgebraInvolution ℝ (Matrix (Fin n) (Fin n) K) where
  linear := {
    toFun A := Matrix.of fun i j => (-1 : K) ^ i.val * σ (A j.rev i.rev) * (-1) ^ j.val
    map_add' A B := by ext; simp [mul_add,add_mul]
    map_smul' r A := by
      ext
      simp [Algebra.smul_def]
      ring }
  map_one := by
    ext i j
    by_cases h : i = j
    · subst j; simp [← mul_pow]
    · simp [h,Fin.rev_injective.ne (Ne.symm h)]
  map_mul A B := by
    ext i j
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,Matrix.mul_apply,map_sum,map_mul,
      Finset.mul_sum,Finset.sum_mul]
    refine (Equiv.sum_comp Fin.revPerm (fun k => (-1 : K) ^ i.val *
      (σ (A j.rev k) * σ (B k i.rev)) * (-1) ^ j.val)).symm.trans ?_
    apply Finset.sum_congr rfl
    intro k _
    have e : ((-1 : K) ^ k.val) * (-1) ^ k.val = 1 := by rw [← mul_pow]; simp
    change (-1 : K) ^ i.val * (σ (A j.rev k.rev) * σ (B k.rev i.rev)) * (-1) ^ j.val = _
    calc
      _ = (-1 : K) ^ i.val * (σ (A j.rev k.rev) * σ (B k.rev i.rev)) * (-1) ^ j.val *
          ((-1) ^ k.val * (-1) ^ k.val) := by rw [e,mul_one]
      _ = _ := by ac_rfl
  involutive A := by
    have sign (k : Fin n) : (-1 : K) ^ k.val * (-1) ^ k.rev.val = (-1) ^ (n - 1) := by
      rw [← pow_add,Fin.val_rev,show k.val + (n - (k.val + 1)) = n - 1 by omega]
    ext i j
    simp only [LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,map_mul,map_pow,map_neg,map_one,
      Fin.rev_rev,hσ _]
    calc
      _ = A i j * (((-1 : K) ^ i.val * (-1) ^ i.rev.val) *
          ((-1) ^ j.val * (-1) ^ j.rev.val)) := by ac_rfl
      _ = A i j := by rw [sign,sign,← pow_add,← two_mul,pow_mul]; simp

theorem adjoint_apply (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    adjoint n σ hσ A i j = (-1 : K) ^ i.val * σ (A j.rev i.rev) * (-1) ^ j.val := rfl

/-- The group twist, with the inverse taken once. -/
def twist (n : ℕ) (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ) :
    GeneralLinear n K ≃* GeneralLinear n K :=
  (adjoint n σ hσ).inverseUnits

theorem twist_apply (g : GeneralLinear n K) (i j : Fin n) :
    (twist n σ hσ g).val i j = (-1 : K) ^ i.val * σ ((g⁻¹).val j.rev i.rev) * (-1) ^ j.val := rfl

theorem twist_involutive : Function.Involutive (twist n σ hσ) :=
  fun g => (twist n σ hσ).left_inv g

theorem twist_upper {i j : Fin n} (hij : i.val + 1 = j.val) (x : K)
    {g : GeneralLinear n K} (hg : g.val = 1 + Matrix.single i j x) :
    (twist n σ hσ g).val = 1 + Matrix.single j.rev i.rev (σ x) := by
  have hinv : (g⁻¹).val = 1 - Matrix.single i j x := by
    have hm : g.val * (1 - Matrix.single i j x) = 1 := by
      rw [hg,mul_sub,mul_one,add_mul,one_mul,Matrix.single_mul_single_of_ne _ _ _ _ (by omega),
        add_zero,add_sub_cancel_right]
    have e := congrArg (fun A => (g⁻¹).val * A) hm
    simpa only [← mul_assoc,g.inv_mul,one_mul,mul_one] using e.symm
  change adjoint n σ hσ (g⁻¹).val = _
  rw [hinv,show adjoint n σ hσ (1 - Matrix.single i j x) =
    1 - adjoint n σ hσ (Matrix.single i j x) from
      (map_sub (adjoint n σ hσ).linear _ _).trans (by rw [(adjoint n σ hσ).map_one])]
  rw [sub_eq_add_neg]
  congr 1
  ext a b
  rw [Matrix.neg_apply,adjoint_apply,Matrix.single_apply,Matrix.single_apply]
  by_cases he : i = b.rev ∧ j = a.rev
  · have ha := (Fin.rev_eq_iff.mpr he.2)
    have hb := (Fin.rev_eq_iff.mpr he.1)
    rw [ite_eq_left he,ite_eq_left ⟨ha,hb⟩]
    have e : a.val + 1 = b.val := by
      rw [← ha,← hb,Fin.val_rev,Fin.val_rev]
      omega
    rw [← e,pow_succ,mul_right_comm]
    simp [← mul_pow]
  · have hn : ¬(j.rev = a ∧ i.rev = b) :=
      fun H => he ⟨Fin.rev_eq_iff.mp H.2,Fin.rev_eq_iff.mp H.1⟩
    rw [ite_eq_right he,ite_eq_right hn,map_zero,mul_zero,zero_mul,neg_zero]

theorem adjoint_diag {X : Matrix (Fin n) (Fin n) K} (hx : X.IsDiag) :
    adjoint n σ hσ X = Matrix.diagonal fun i => σ (X i.rev i.rev) := by
  ext i j
  rw [adjoint_apply]
  by_cases he : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq,mul_right_comm,← mul_pow]
    simp
  · rw [hx (Fin.rev_injective.ne (Ne.symm he)),map_zero,mul_zero,zero_mul,Matrix.diagonal_apply_ne _ he]

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar)

include hu hd in
theorem split_mem (X : P.pair.splitPart) : -adjoint n σ hσ X.val ∈ P.pair.splitPart := by
  obtain ⟨hx,_⟩ := P.scalar_of_injective completeLabel_strictMono.injective X.val X.property
  rw [adjoint_diag σ hσ hx]
  have he (i : Fin n) : σ (X.val i i) = algebraMap ℝ K (RCLike.re (X.val i i)) := by
    rw [← σ.commutes]
    exact congrArg σ (SplitBlock.diag_real (P := P) hd X i).symm
  refine P.complete_minimal _ (ArchimedeanGLFactor.mem_glLie R hu _) ?_ ?_
  · rw [hd]
    change (-Matrix.diagonal _)ᴴ = _
    ext i j
    by_cases e : i = j <;> simp [e,Ne.symm,he,RCLike.algebraMap_eq_ofReal]
  · intro Y hy
    rw [← (P.scalar_of_injective completeLabel_strictMono.injective Y hy).1.diagonal_diag,
      mul_neg,neg_mul,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp [mul_comm]

/-- The differential of the twist restricted to the split part. -/
def split (σ : K ≃ₐ[ℝ] K) (hσ : Function.Involutive σ) (P : FlagPair R completeLabel)
    (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar) :
    P.pair.splitPart ≃ₗ[ℝ] P.pair.splitPart :=
  let f := ((-(adjoint n σ hσ).linear).comp P.pair.splitPart.subtype).codRestrict P.pair.splitPart
    (split_mem σ hσ P hu hd)
  have hf : Function.Involutive f := by
    intro X
    apply Subtype.ext
    change -(adjoint n σ hσ).linear (-(adjoint n σ hσ).linear X.val) = X.val
    rw [map_neg,neg_neg]
    exact (adjoint n σ hσ).involutive _
  { toLinearMap := f, invFun := f, left_inv := hf, right_inv := hf }

theorem regular : (split σ hσ P hu hd).symm P.pair.regularElement = P.pair.regularElement := by
  apply Subtype.ext
  change -adjoint n σ hσ P.pair.regular = P.pair.regular
  rw [P.regular,adjoint_diag σ hσ (Matrix.isDiag_diagonal _)]
  ext i j
  by_cases e : i = j <;> simp [e,completeLabel_selfDual j]

theorem inverseTwist :
    ParabolicPair.InverseTwist (S := P.pair) (T := P.pair) (twist n σ hσ) (adjoint n σ hσ)
      (split σ hσ P hu hd) where
  units g := by rw [hu]; rfl
  split _ := rfl
  positive β hβ := by rw [regular]; exact hβ.2

end LinearPinning
end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
