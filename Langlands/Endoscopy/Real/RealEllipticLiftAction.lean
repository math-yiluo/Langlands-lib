import Langlands.Endoscopy.Real.RealEllipticRankOne

/-! # Action of the Clifford rank one lifts on the diagonal torus -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding pairing
open EllipticFiltration EllipticWord EllipticSpin EllipticKostant
open EllipticPosition EllipticSplitting
open _root_.Matrix hiding diagonal row col
open _root_.Matrix.SpecialLinearGroup

variable {m : ℕ}

theorem shear_entry (i j k : Index m) (z : ℂ) (x : Space m ℂ) :
    (shearMatrix i j z *ᵥ x) k = x k + (if k = i then z * x j else 0) +
      (if k = j.swap then -z * x i.swap else 0) := by
  rw [shearMatrix,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,
    Matrix.single_mulVec,Matrix.single_mulVec]
  simp [Function.update_apply]

theorem reflection_word (z : ℂˣ) : EllipticKostant.reflection z =
    upper z.val * lower (-(z⁻¹).val) * upper z.val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [EllipticKostant.reflection,diagonal,lift,upper,lower,diag2_coe,transvection_coe,
      Matrix.mul_apply,Fin.sum_univ_two]

/-- The row signs of the pinned representative of a reflection. -/
def liftSign (a : Upper m) (k : Index m) : ℂ :=
  if k = row a ∨ k = (row a).swap then -1 else 1

def axisWeight : Index m → Weight m
  | .inl i => axis i
  | .inr i => -axis i

theorem weight_swap (k : Index m) : axisWeight k.swap = -axisWeight k := by
  cases k <;> simp [axisWeight]

theorem weight_pairing (k : Index m) (v : Y m) (z : ℂˣ) :
    torus (project (evaluate (pairing v) z)) k = (↑(z ^ axisWeight k v) : ℂ) := by
  cases k <;> simp [torus,project,evaluate,pairing,axisWeight]

theorem weight_coroot (a : Upper m) (k : Index m) :
    axisWeight k (coroot a) = if k = col a then 1 else if k = row a then -1
      else if k = (col a).swap then -1 else if k = (row a).swap then 1 else 0 := by
  rcases a with ⟨p,b⟩
  have h := distinct p
  cases b <;> cases k <;> simp [axisWeight,col,row,coroot,axis,Pi.single_apply] <;> grind

theorem weight_reflect (a : Upper m) (k : Index m) (v : Y m) :
    axisWeight k (EllipticWord.reflection a v) = axisWeight (switch a k) v := by
  have h : root a = axisWeight (col a) - axisWeight (row a) := by
    rcases a with ⟨p,b⟩
    cases b <;> simp [root,col,row,axisWeight]
  change axisWeight k (reflectIn a v) = _
  rw [reflectIn,map_sub,map_smul,smul_eq_mul,weight_coroot,h,LinearMap.sub_apply]
  have h₁ := off_diagonal a
  have h₂ := distinct_planes a
  have h₃ : (row a).swap ≠ col a := fun e => h₂ (by rw [← e]; simp)
  have h₄ := swapped h₁
  have h₅ := swap_ne (row a)
  have h₆ := swap_ne (col a)
  have h₇ := weight_swap (row a)
  have h₈ := weight_swap (col a)
  simp only [switch,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  grind [LinearMap.neg_apply]

theorem reflection_entry (a : Upper m) (z : ℂˣ) (x : Space m ℂ) (k : Index m) :
    (vector m (rootGroup a (EllipticKostant.reflection z)) *ᵥ x) k =
      torus (project (evaluate (exponent a) z)) k * (liftSign a k * x (switch a k)) := by
  have he : exponent a = pairing (coroot a) := rfl
  rw [he,weight_pairing,weight_coroot,reflection_word]
  simp only [map_mul,root_upper,root_lower,← Matrix.mulVec_mulVec,shear_entry]
  have h := off_diagonal a
  have hs := distinct_planes a
  have ht : (row a).swap ≠ col a := fun e => hs (by rw [← e]; simp)
  have hc := swap_ne (col a)
  have hr := swap_ne (row a)
  have hp := swapped h
  have h0 := z.ne_zero
  by_cases h₁ : k = col a
  · subst k
    simp [switch,Equiv.swap_apply_def,liftSign,h,h.symm,hs.symm,ht.symm,hc.symm,hr.symm]
    field_simp; ring
  by_cases h₂ : k = row a
  · subst k
    simp [switch,Equiv.swap_apply_def,liftSign,h,hs.symm,ht.symm,hr.symm]
    field_simp; ring
  by_cases h₃ : k = (col a).swap
  · subst k
    simp [switch,Equiv.swap_apply_def,liftSign,hs,ht,hc,hr,hp.symm]
    field_simp; ring
  by_cases h₄ : k = (row a).swap
  · subst k
    simp [switch,Equiv.swap_apply_def,liftSign,hs,ht,hc,hr,hp,hp.symm]
    field_simp; ring
  simp [switch,Equiv.swap_apply_def,liftSign,h₁,h₂,h₃,h₄]

theorem lift_entry (a : Upper m) (x : Space m ℂ) (k : Index m) :
    (vector m (rootGroup a lift) *ᵥ x) k = liftSign a k * x (switch a k) := by
  have h : diagonal 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagonal,diag2_coe]
  have he := reflection_entry a 1 x k
  rw [EllipticKostant.reflection,h,one_mul,map_one,map_one,torus_one,Pi.one_apply,one_mul] at he
  exact he

variable [NeZero m]

theorem vector_diagonal (a : Upper m) (z : ℂˣ) :
    vector m (rootGroup a (diagonal z)) = vector m (embed m (evaluate (exponent a) z)) := by
  have he : vector m (rootGroup a (EllipticKostant.reflection z)) =
      vector m (embed m (evaluate (exponent a) z)) * vector m (rootGroup a lift) := by
    apply Matrix.mulVec_injective
    funext x k
    rw [reflection_entry,weights,← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,lift_entry]
  rw [EllipticKostant.reflection,map_mul,map_mul] at he
  have hi := congrArg (fun M => M * vector m (rootGroup a lift)⁻¹) he
  simp only [mul_assoc] at hi
  have hh : vector m (rootGroup a lift) * vector m (rootGroup a lift)⁻¹ = 1 := by
    rw [← map_mul,mul_inv_cancel,map_one]
  simpa only [hh,mul_one] using hi

theorem vector_conjugate (a : Upper m) (v : Y m) (z : ℂˣ) :
    vector m (rootGroup a lift * embed m (evaluate (pairing v) z) * (rootGroup a lift)⁻¹) =
      vector m (embed m (evaluate (pairing (EllipticWord.reflection a v)) z)) := by
  have he : vector m (rootGroup a lift) * vector m (embed m (evaluate (pairing v) z)) =
      vector m (embed m (evaluate (pairing (EllipticWord.reflection a v)) z)) *
        vector m (rootGroup a lift) := by
    apply Matrix.mulVec_injective
    funext x k
    rw [weights,weights,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,lift_entry,
      Matrix.mulVec_diagonal,Matrix.mulVec_diagonal,lift_entry,weight_pairing,
      weight_pairing,weight_reflect,mul_left_comm]
  rw [map_mul,map_mul,he,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]

theorem unit_root (z : ℂˣ) : ∃ w : ℂˣ, w ^ 2 = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq z.val zero_lt_two
  have hn : x ≠ 0 := fun e => z.ne_zero (hx.symm.trans (by simp [e]))
  exact ⟨Units.mk0 x hn,Units.ext (by simpa using hx)⟩

theorem diagonal_sq (z : ℂˣ) : diagonal (z ^ 2) = diagonal z ^ 2 := by
  rw [sq,sq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonal,diag2_coe,Matrix.mul_apply,Fin.sum_univ_two]

theorem root_diagonal (a : Upper m) (z : ℂˣ) :
    rootGroup a (diagonal z) = embed m (evaluate (exponent a) z) := by
  obtain ⟨w,rfl⟩ := unit_root z
  rw [diagonal_sq,map_pow,map_pow,map_pow]
  exact EllipticExponential.same_square (vectorTorus m) (vector_diagonal a w)

theorem root_conjugate (a : Upper m) (v : Y m) (z : ℂˣ) :
    rootGroup a lift * embed m (evaluate (pairing v) z) =
      embed m (evaluate (pairing (EllipticWord.reflection a v)) z) * rootGroup a lift := by
  obtain ⟨w,rfl⟩ := unit_root z
  have he := EllipticExponential.same_square (vectorTorus m) (vector_conjugate a v w)
  rw [map_pow,map_pow,map_pow,map_pow,← he]
  rw [sq,sq]
  group

theorem onTorus (m : ℕ) [NeZero m] : OnTorus (embed m) simple where
  diagonal_eq a := root_diagonal a.val
  conjugate a := root_conjugate a.val

end Langlands.Endoscopy.Real.EllipticClifford
