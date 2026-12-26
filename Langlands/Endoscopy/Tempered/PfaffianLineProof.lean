import Langlands.Endoscopy.Tempered.PfaffianLineStatement
import Langlands.Endoscopy.Tempered.PfaffianSumProof
import Langlands.Endoscopy.Tempered.PfaffianBlocksProof
import Langlands.Endoscopy.Tempered.SkewPairsProof
import Mathlib.Data.Matrix.Basis

/-! # Varying the last skew block -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix

theorem pfaffianLine : PfaffianLineStatement := by
  intro F _ _ ι _ _ m e A ha hr
  obtain ⟨g,hg,ho,hu⟩ := skewPairs m e A ha hr
  have hd := g.isUnit_iff_isUnit_det.mp hg
  let B := gᵀ * A * g
  let r := e (none,false)
  let s := e (none,true)
  let Z : Matrix ι ι F := single r s 1 - single s r 1
  have hZ : Zᵀ = -Z := by
    unfold Z
    rw [transpose_sub, transpose_single, transpose_single, neg_sub]
  have hZ0 (j k : Option (Fin m)) (h : j ≠ k) (b c : Bool) :
      Z (e (j,b)) (e (k,c)) = 0 := by
    cases j <;> cases k
    · exact (h rfl).elim
    all_goals simp [Z, r, s, single, e.injective.eq_iff]
  let M : F := (Nat.factorial (m+1) : F) * 2 ^ (m+1)
  have hM : M ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ two_ne_zero)
  have hb (d : F) : pfaffianSum e (B + d • Z) = M * (B r s + d) := by
    let a := fun j : Option (Fin m) => (B + d • Z) (e (j,false)) (e (j,true))
    have ht : (B + d • Z)ᵀ = -(B + d • Z) := by
      simp [B, transpose_mul, ha, hZ, Matrix.mul_assoc, add_comm]
    have hu' (j : Fin m) : a (some j) = 1 := by
      simp [a, B, Z, hu, r, s, single, e.injective.eq_iff]
    have hn : a none = B r s + d := by
      have hrs : r ≠ s := e.injective.ne (by simp)
      simp [a, ← show r = e (none,false) from rfl, ← show s = e (none,true) from rfl,
        Z, single, hrs, Ne.symm hrs]
    rw [pfaffianBlocks e _ a (fun j k h b c => by simp [B, ho j k h, hZ0 j k h])
      (fun _ => rfl) (fun j => congrFun (congrFun ht (e (j,false))) (e (j,true))),
      Fintype.prod_option, hn]
    simp [hu', M]
  let Y := (g⁻¹)ᵀ * Z * g⁻¹
  have hY : Yᵀ = -Y := by simp [Y, transpose_mul, hZ, Matrix.mul_assoc]
  have hgY : gᵀ * Y * g = Z := by
    unfold Y
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul g hd,
      transpose_one, one_mul, nonsing_inv_mul_cancel_right _ _ hd]
  have hp (d : F) : g.det * pfaffianSum e (A + d • Y) = M * (B r s + d) := by
    rw [← (pfaffianSum_laws e _).1 g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, hgY]
    exact hb d
  have hp0 : g.det * pfaffianSum e A = M * B r s := by simpa using hp 0
  refine ⟨(M⁻¹ * g.det) • Y, by rw [transpose_smul, hY, smul_neg], ?_⟩
  intro t
  apply mul_left_cancel₀ hd.ne_zero
  rw [smul_smul, hp, mul_add g.det, hp0, mul_add, mul_left_comm M t, ← mul_assoc M,
    mul_inv_cancel₀ hM, one_mul, mul_comm t]

end Langlands.Endoscopy.Tempered
