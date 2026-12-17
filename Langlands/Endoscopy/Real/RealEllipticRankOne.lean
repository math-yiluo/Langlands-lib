import Langlands.Endoscopy.Real.RealEllipticShear

/-! # Rank one homomorphisms into the paired Clifford spin group -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal EllipticFiltration EllipticSpin EllipticWord EllipticKostant
open Langlands.QuadraticForm
open _root_.Matrix.SpecialLinearGroup

variable {m : ℕ} {i j : Index m}

/-- The matrix unit formula for a rank one action in the Clifford algebra. -/
def block (i j : Index m) (A : SL) : Cl m :=
  let e := blade i j
  let f := blade j i
  1 + (A 0 0 - 1) • (e*f) + A 0 1 • e + A 1 0 • f + (A 1 1 - 1) • (f*e)

theorem block_one (i j : Index m) : block i j 1 = 1 := by simp [block]

theorem block_upper (i j : Index m) (z : ℂ) :
    block i j (upper z) = 1 + z • blade i j := by
  simp [block,upper,transvection_coe]

theorem block_lower (i j : Index m) (z : ℂ) :
    block i j (lower z) = 1 + z • blade j i := by
  simp [block,lower,transvection_coe]

theorem block_mul_upper (h : i ≠ j) (hs : i.swap ≠ j) (A : SL) (z : ℂ) :
    block i j (A * upper z) = block i j A * block i j (upper z) := by
  rw [block_upper]
  simp [block,upper,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
    mul_add,add_mul,blade_triple h hs,
    show blade j i * blade i j * blade i j = 0 by rw [mul_assoc,blade_sq h,mul_zero],blade_sq h]
  module

theorem block_mul_lower (h : i ≠ j) (hs : i.swap ≠ j) (A : SL) (z : ℂ) :
    block i j (A * lower z) = block i j A * block i j (lower z) := by
  have hs' : j.swap ≠ i := fun e => hs (by rw [← e]; simp)
  rw [block_lower]
  simp [block,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
    mul_add,add_mul,blade_triple h.symm hs',
    show blade i j * blade j i * blade j i = 0 by rw [mul_assoc,blade_sq h.symm,mul_zero],
    blade_sq h.symm]
  module

theorem induction_SL (P : SL → Prop) (hu : ∀ z, P (upper z)) (hl : ∀ z, P (lower z))
    (hm : ∀ A B, P A → P B → P (A * B)) (A : SL) : P A := by
  apply Matrix.SL2.transvection_induction P _ hm A
  intro i j h z
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact hu z
  · exact hl z
  · exact (h rfl).elim

theorem block_mul (h : i ≠ j) (hs : i.swap ≠ j) (A B : SL) :
    block i j (A * B) = block i j A * block i j B := by
  revert A
  apply induction_SL (fun B => ∀ A, block i j (A * B) = block i j A * block i j B) _ _ _ B
  · intro z A; exact block_mul_upper h hs A z
  · intro z A; exact block_mul_lower h hs A z
  · intro C D hc hd A
    rw [← mul_assoc,hd,hc,hd,mul_assoc]

theorem block_lift (h : i ≠ j) (hs : i.swap ≠ j) (A : SL) :
    ∃ g : Spin m, (CliffordSpinLift.unit (quad m) g : Cl m) = block i j A := by
  induction A using induction_SL with
  | hu z => exact ⟨shear h z,(block_upper i j z).symm⟩
  | hl z => exact ⟨shear h.symm z,(block_lower i j z).symm⟩
  | hm A B ha hb =>
    obtain ⟨g,hg⟩ := ha
    obtain ⟨k,hk⟩ := hb
    exact ⟨g*k, by rw [map_mul,Units.val_mul,hg,hk,block_mul h hs]⟩

/-- The spin homomorphism with elementary actions in two distinct planes. -/
def rankOne (h : i ≠ j) (hs : i.swap ≠ j) : SL →* Spin m where
  toFun A := (block_lift h hs A).choose
  map_one' := by
    apply unit_injective
    apply Units.ext
    rw [(block_lift h hs 1).choose_spec,block_one,map_one]; rfl
  map_mul' A B := by
    apply unit_injective
    apply Units.ext
    rw [map_mul,Units.val_mul,(block_lift h hs _).choose_spec,(block_lift h hs _).choose_spec,
      (block_lift h hs _).choose_spec,block_mul h hs]

theorem rankOne_upper (h : i ≠ j) (hs : i.swap ≠ j) (z : ℂ) :
    rankOne h hs (upper z) = shear h z := by
  apply unit_injective
  apply Units.ext
  exact (block_lift h hs _).choose_spec.trans (block_upper _ _ _)

theorem rankOne_lower (h : i ≠ j) (hs : i.swap ≠ j) (z : ℂ) :
    rankOne h hs (lower z) = shear h.symm z := by
  apply unit_injective
  apply Units.ext
  exact (block_lift h hs _).choose_spec.trans (block_lower _ _ _)

theorem distinct_planes (a : Upper m) : (col a).swap ≠ row a := by
  rcases a with ⟨p,b⟩
  cases b <;> simp [col,row,distinct p]

def rootGroup (a : Upper m) : SL →* Spin m :=
  rankOne (off_diagonal a).symm (distinct_planes a)

def simple (a : Wall m) : SL →* Spin m := rootGroup a.val

theorem root_upper (a : Upper m) (z : ℂ) :
    vector m (rootGroup a (upper z)) = shearMatrix (col a) (row a) z := by
  rw [rootGroup,rankOne_upper,vector_shear]

theorem root_lower (a : Upper m) (z : ℂ) :
    vector m (rootGroup a (lower z)) = shearMatrix (row a) (col a) z := by
  rw [rootGroup,rankOne_lower,vector_shear]

theorem pinned (a : Wall m) : vector m (simple a (upper 1)) (col a.val) (row a.val) = 1 := by
  rw [simple,root_upper,shearMatrix,Matrix.add_apply,Matrix.add_apply,
    Matrix.one_apply_ne (off_diagonal a.val).symm,Matrix.single_apply_same]
  have h : (row a.val).swap ≠ col a.val := fun e => distinct_planes a.val (by rw [← e]; simp)
  simp [Matrix.single,h]

end Langlands.Endoscopy.Real.EllipticClifford
