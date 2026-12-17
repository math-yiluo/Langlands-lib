import Langlands.Endoscopy.Real.RealEllipticCliffordTorus
import Mathlib.LinearAlgebra.Matrix.Transvection

/-! # Elementary orthogonal transformations in the Clifford model -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration Langlands.QuadraticForm CliffordAlgebra
open _root_.Matrix

variable {m : ℕ}

theorem swap_ne (i : Index m) : i.swap ≠ i := by cases i <;> simp

theorem swapped {i j : Index m} (h : i ≠ j) : i.swap ≠ j.swap := by
  intro e
  apply h
  simpa using congrArg Sum.swap e

theorem iota_injective (m : ℕ) : Function.Injective (ι (quad m)) := by
  intro x y h
  funext i
  have hx (v : Space m ℂ) : gen i.swap * ι (quad m) v + ι (quad m) v * gen i.swap =
      algebraMap ℂ (Cl m) (v i) := by
    unfold gen
    rw [ι_mul_ι_add_swap,← QuadraticMap.polarBilin_apply_apply,polar_single]
    simp
  apply (algebraMap ℂ (Cl m)).injective
  rw [← hx,← hx,h]

/-- A spin element is determined by its Clifford unit. -/
theorem unit_injective (m : ℕ) : Function.Injective (CliffordSpinLift.unit (quad m)) := by
  intro g h e
  refine Subtype.ext (Prod.ext e ?_)
  change CliffordSpinLift.vectorAction (quad m) g = CliffordSpinLift.vectorAction (quad m) h
  apply LinearEquiv.ext
  intro x
  apply iota_injective m
  rw [← CliffordSpinLift.unit_conj_vector,← CliffordSpinLift.unit_conj_vector,e]

/-- The root operator with positive coefficient in position `(i,j)`. -/
def blade (i j : Index m) : Cl m := gen i * gen j.swap

variable {i j : Index m}

theorem reverse_blade (h : i ≠ j) : reverse (blade i j) = -blade i j := by
  unfold blade gen
  rw [reverse.map_mul,reverse_ι,reverse_ι]
  exact anti (j := j.swap) (k := i) (by simpa using h.symm)

theorem blade_sq (h : i ≠ j) : blade i j * blade i j = 0 := by
  have ha := anti (j := j.swap) (k := i) (by simpa using h.symm)
  unfold blade
  rw [mul_assoc,← mul_assoc (gen j.swap),ha,neg_mul,mul_neg,← mul_assoc,
    ← mul_assoc,square_zero,zero_mul,zero_mul,neg_zero]

theorem blade_triple (h : i ≠ j) (hs : i.swap ≠ j) :
    blade i j * blade j i * blade i j = blade i j := by
  have aux (k : Index m) : gen k * gen k.swap * gen k = gen k := by
    have hk : gen k.swap * gen k = 1 - gen k * gen k.swap := by
      apply eq_sub_of_add_eq
      simpa using anticommutator k.swap k
    rw [mul_assoc,hk,mul_sub,mul_one,← mul_assoc,square_zero,zero_mul,sub_zero]
  have hh : j.swap ≠ i := fun e => hs (by rw [← e]; simp)
  have hc : Commute (gen j.swap * gen j) (gen i.swap * gen i) := by
    have hc' (k : Index m) (h₁ : j ≠ k) (h₂ : j.swap ≠ k) :
        Commute (gen j.swap * gen j) (gen k) := by
      change gen j.swap * gen j * gen k = gen k * (gen j.swap * gen j)
      rw [mul_assoc,anti (j := j) h₂,mul_neg,← mul_assoc,
        anti (j := j.swap) (k := k) (by simpa using h₁),neg_mul,neg_neg,mul_assoc]
    exact Commute.mul_right (hc' _ hs.symm (swapped h.symm)) (hc' _ h.symm hh)
  calc
    _ = gen i * ((gen j.swap * gen j) * (gen i.swap * gen i)) * gen j.swap := by
      simp only [blade,mul_assoc]
    _ = (gen i * gen i.swap * gen i) * (gen j.swap * gen j * gen j.swap) := by
      rw [hc.eq]; simp only [mul_assoc]
    _ = _ := by
      have e := aux j.swap
      rw [Sum.swap_swap] at e
      rw [aux,e]; rfl

theorem gen_vector (k : Index m) (x : Space m ℂ) :
    gen k * ι (quad m) x = x k.swap • (1 : Cl m) - ι (quad m) x * gen k := by
  unfold gen
  rw [ι_mul_ι_comm,← QuadraticMap.polarBilin_apply_apply,polar_single,Algebra.smul_def,mul_one]

theorem blade_vector (i j : Index m) (x : Space m ℂ) :
    blade i j * ι (quad m) x = ι (quad m) x * blade i j +
      (x j • gen i - x i.swap • gen j.swap) := by
  rw [blade,mul_assoc,gen_vector,Sum.swap_swap,mul_sub,mul_smul_comm,mul_one,
    ← mul_assoc,gen_vector,sub_mul,smul_mul_assoc,one_mul,mul_assoc]
  abel

theorem vector_blade_zero (h : i ≠ j) (x : Space m ℂ) :
    (x j • gen i - x i.swap • gen j.swap) * blade i j = 0 := by
  have ha := anti (j := j.swap) (k := i) (by simpa using h.symm)
  rw [sub_mul,smul_mul_assoc,smul_mul_assoc,blade,← mul_assoc,square_zero,zero_mul,
    ← mul_assoc,ha,neg_mul,mul_assoc,square_zero,mul_zero,neg_zero,smul_zero,smul_zero,sub_zero]

def shearMatrix (i j : Index m) (z : ℂ) : Mat m :=
  1 + Matrix.single i j z + Matrix.single j.swap i.swap (-z)

theorem shear_det (h : i ≠ j) (z : ℂ) : (shearMatrix i j z).det = 1 := by
  have e : shearMatrix i j z = Matrix.transvection i j z * Matrix.transvection j.swap i.swap (-z) := by
    rw [Matrix.transvection,Matrix.transvection,mul_add,mul_one,add_mul,one_mul,
      Matrix.single_mul_single_of_ne _ _ _ _ (swap_ne j).symm,add_zero]
    rfl
  rw [e,Matrix.det_mul,Matrix.det_transvection_of_ne _ _ h,
    Matrix.det_transvection_of_ne _ _ (swapped h.symm),one_mul]

theorem shear_apply (i j : Index m) (z : ℂ) (x : Space m ℂ) :
    ι (quad m) (shearMatrix i j z *ᵥ x) = ι (quad m) x + z •
      (x j • gen i - x i.swap • gen j.swap) := by
  have eq (k l : Index m) (c : ℂ) : Matrix.single k l c *ᵥ x =
      c • x l • Pi.single k (1 : ℂ) := by
    rw [Matrix.single_mulVec]
    funext r
    by_cases h : r = k <;> simp [h]
  rw [shearMatrix,Matrix.add_mulVec,Matrix.add_mulVec,Matrix.one_mulVec,eq,eq]
  simp only [map_add,map_smul,gen,map_neg,smul_add,neg_smul,smul_neg,sub_eq_add_neg,add_assoc]

theorem shear_intertwine (h : i ≠ j) (z : ℂ) (x : Space m ℂ) :
    (1 + z • blade i j) * ι (quad m) x =
      ι (quad m) (shearMatrix i j z *ᵥ x) * (1 + z • blade i j) := by
  rw [shear_apply,add_mul,one_mul,smul_mul_assoc,blade_vector,mul_add,mul_one,
    mul_smul_comm,add_mul,smul_mul_assoc,vector_blade_zero h,smul_zero,add_zero,smul_add]
  abel

theorem shear_product (h : i ≠ j) (z w : ℂ) :
    (1 + z • blade i j) * (1 + w • blade i j) = 1 + (z+w) • blade i j := by
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,blade_sq h,
    smul_zero,smul_zero,add_zero,add_smul]
  abel

/-- The elementary lift is the even Clifford unit with the indicated linear action. -/
def shear (h : i ≠ j) (z : ℂ) : Spin m :=
  let u : (Cl m)ˣ := {
    val := 1 + z • blade i j
    inv := 1 + (-z) • blade i j
    val_inv := by rw [shear_product h]; simp
    inv_val := by rw [shear_product h]; simp }
  let f := (shearMatrix i j z).toLinearEquiv'
    (Matrix.invertibleOfIsUnitDet _ (by rw [shear_det h]; exact isUnit_one))
  ⟨(u,f),by
    refine ⟨?_,?_,?_,shear_intertwine h z⟩
    · change involute (1 + z • blade i j) = 1 + z • blade i j
      simp [blade,gen]
    · change reverse (1 + z • blade i j) * (1 + z • blade i j) = 1
      rw [map_add,reverse.map_one,map_smul,reverse_blade h,smul_neg,← neg_smul,shear_product h]
      simp
    · apply Units.ext
      change (LinearEquiv.det f : ℂ) = 1
      rw [LinearEquiv.coe_det,← LinearMap.det_toMatrix']
      change (LinearMap.toMatrix' (Matrix.toLin' (shearMatrix i j z))).det = 1
      rw [LinearMap.toMatrix'_toLin',shear_det h]⟩

theorem unit_shear (h : i ≠ j) (z : ℂ) :
    (CliffordSpinLift.unit (quad m) (shear h z) : Cl m) = 1 + z • blade i j := rfl

theorem vector_shear (h : i ≠ j) (z : ℂ) : vector m (shear h z) = shearMatrix i j z :=
  LinearMap.toMatrix'_toLin' _

theorem shear_add (h : i ≠ j) (z w : ℂ) : shear h (z+w) = shear h z * shear h w := by
  apply unit_injective
  apply Units.ext
  rw [map_mul,Units.val_mul,unit_shear,unit_shear,unit_shear,shear_product h]

theorem shear_zero (h : i ≠ j) : shear h 0 = 1 := by
  apply unit_injective
  apply Units.ext
  simp [unit_shear]

end Langlands.Endoscopy.Real.EllipticClifford
