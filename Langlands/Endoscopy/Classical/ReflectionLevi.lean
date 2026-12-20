import Langlands.Endoscopy.Classical.ReflectionInduction
import Langlands.Endoscopy.Classical.ReflectionRoots
import Langlands.Endoscopy.Parameter.UnitaryExtension

/-! # Parameters of the classical Levi and the reflection -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Representation
open scoped Classical

variable {Γ : Type*} [Group Γ] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

namespace Unitary
open Parameter.UnitaryExtension Shimura.KottwitzDual

/-- The form implementing the pinned action on the residual dual GL. -/
def pinned (n : ℕ) : Form (Fin n) where
  H := signedAntidiagonalUnit n ℂ
  ε := (-1 : ℂ) ^ (n+1)
  sign := by rw [← mul_pow]; simp
  symm := by
    cases n with
    | zero => ext i; exact Fin.elim0 i
    | succ n =>
      let A := signedAntidiagonal (n+1) ℂ
      have hs : A * A = (-1 : ℂ) ^ n • (1 : Sq (Fin (n+1))) := by
        rw [show A = signedAntidiagonal (n+1) ℂ from rfl, signedAntidiagonal_mul_self]
        ext i j
        simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
      change Aᵀ = (-1 : ℂ) ^ (n+1+1) • A
      have he : (-1 : ℂ) ^ (n+1+1) = (-1 : ℂ) ^ n := by rw [pow_succ, pow_succ]; ring
      rw [he]
      have e := congrArg (fun B => Aᵀ * B) hs
      rw [← Matrix.mul_assoc, show Aᵀ * A = 1 from signedAntidiagonal_transpose_mul _ _,
        Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at e
      have e' := congrArg ((-1 : ℂ) ^ n • ·) e
      rw [smul_smul, ← mul_pow] at e'
      simpa using e'.symm

theorem theta_pinned {n : ℕ} (m : (Sq (Fin n))ˣ) :
    Parameter.UnitaryExtension.theta n m = conjugate (pinned n) m := by
  rw [Parameter.UnitaryExtension.theta, glTwist_one]
  apply Units.ext
  rfl

variable {H : Subgroup Γ} (l : Lift H) (ρ : H →* (Sq I)ˣ)

def outer (x : Γ) : (Sq I)ˣ :=
  if h : x ∈ H then ρ ⟨x,h⟩ else
    ρ ⟨x*l.c⁻¹, by simp [Subgroup.mul_mem_iff_of_index_two l.index, h, l.outside]⟩

theorem outer_in (x : Γ) (hx : x ∈ H) (y : Γ) :
    outer l ρ (x*y) = outer l ρ x * outer l ρ y := by
  by_cases hy : y ∈ H
  · simp only [outer, dite_eq_left (H.mul_mem hx hy), dite_eq_left hx, dite_eq_left hy]
    exact map_mul ρ ⟨x,hx⟩ ⟨y,hy⟩
  · have h : x*y ∉ H := by simp [Subgroup.mul_mem_iff_of_index_two l.index,hx,hy]
    simp only [outer, dite_eq_right h, dite_eq_left hx, dite_eq_right hy]
    rw [← map_mul]
    congr 1
    exact Subtype.ext (mul_assoc _ _ _)

theorem outer_out (x : Γ) (hx : x ∉ H) (y : Γ) :
    outer l ρ (x*y) = outer l ρ x * outer l ρ (l.c*y) := by
  have h : x*l.c⁻¹ ∈ H := by simp [Subgroup.mul_mem_iff_of_index_two l.index,hx,l.outside]
  have e := outer_in l ρ _ h (l.c*y)
  rw [← mul_assoc, inv_mul_cancel_right] at e
  simpa only [outer, dite_eq_left h, dite_eq_right hx] using e

/-- Combine any inducing block and the section of the residual unitary L-group. -/
def ofSection {n : ℕ} (s : Section H l.index n) : Cocycle H I (pinned n) where
  index := l.index
  g := outer l ρ
  u x := outer l ρ (l.c*x)
  m x := (s.hom x).left
  one := by
    simp only [outer, mul_one, dite_eq_left H.one_mem, dite_eq_right l.outside, map_one]
    exact ⟨map_one ρ,rfl,by simp only [mul_inv_cancel]; exact map_one ρ⟩
  inside x hx y := by
    refine ⟨outer_in l ρ x hx y, ?_, ?_⟩
    · simp [s.proj, Parameter.UnitaryExtension.action, hx]
    · have h : l.c*x ∉ H := by simp [Subgroup.mul_mem_iff_of_index_two l.index,hx,l.outside]
      rw [← mul_assoc, outer_out l ρ _ h]
  outside x hx y := by
    refine ⟨outer_out l ρ x hx y, ?_, ?_⟩
    · simp [s.proj, Parameter.UnitaryExtension.action, hx, theta_pinned]
    · have h : l.c*x ∈ H := by simp [Subgroup.mul_mem_iff_of_index_two l.index,hx,l.outside]
      rw [← mul_assoc, outer_in l ρ _ h]

theorem first_ofSection {n : ℕ} (s : Section H l.index n) :
    (ofSection l ρ s).first = ρ := by
  ext x : 1
  change outer l ρ x = ρ x
  rw [outer, dite_eq_left x.property]

theorem middle_ofSection {n : ℕ} (s : Section H l.index n) :
    (ofSection l ρ s).middle = s.restrict := rfl

end Unitary

namespace Form

/-- Residual standard representation including its action over the Weil group.
The character is trivial in the split case. -/
structure Standard (Γ : Type*) [Group Γ] (q : Form J) (η : Γ →* ℂˣ) where
  m : Γ →* (Sq J)ˣ
  isometry : ∀ x, (m x).valᵀ * q.H.val * (m x).val = q.H.val
  determinant : ∀ x, (m x).val.det = (η x).val

namespace Standard
variable {q : Form J} {η : Γ →* ℂˣ} (b d : Standard Γ q η)

/-- Left component relative to a lift of the diagram action. -/
def left (x : Γ) := b.m x * (d.m x)⁻¹

theorem left_mul (x y : Γ) :
    b.left d (x*y) = b.left d x * (d.m x * b.left d y * (d.m x)⁻¹) := by
  simp only [left, map_mul]; group

theorem left_det (x : Γ) : (b.left d x).val.det = 1 := by
  apply mul_right_cancel₀ (show (d.m x).val.det ≠ 0 by rw [d.determinant]; exact Units.ne_zero _)
  rw [← det_mul, ← Units.val_mul, left, inv_mul_cancel_right, b.determinant, one_mul, d.determinant]

theorem left_form (x : Γ) :
    (b.left d x).valᵀ * q.H.val * (b.left d x).val = q.H.val := by
  have e : (d.m x).invᵀ * q.H.val * (d.m x).inv = q.H.val := by
    calc
      _ = (d.m x).invᵀ * ((d.m x).valᵀ * q.H.val * (d.m x).val) * (d.m x).inv := by rw [d.isometry]
      _ = _ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, Units.val_inv,
          transpose_one, Matrix.one_mul, Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]
  change ((b.m x).val * (d.m x).inv)ᵀ * q.H.val * ((b.m x).val * (d.m x).inv) = _
  rw [transpose_mul, Matrix.mul_assoc _ _ q.H.val, ← Matrix.mul_assoc _ (b.m x).val,
    Matrix.mul_assoc _ _ (b.m x).val,
    b.isometry, e]

variable (g : Γ →* (Sq I)ˣ) (s : (Sq I)ˣ) (R : Submodule ℂ (Sq J))
  (hR : ∀ x D, D ∈ R → residualAd (b.m x) D ∈ R)

theorem diagram_action (x : Γ) (p : q.Grades I) :
    q.action (g x) (b.m x) p = q.action (g x) (b.left d x) (q.action 1 (d.m x) p) := by
  rw [← action_mul, mul_one, left, inv_mul_cancel_right]

abbrev QuotDual (q : Form J) (s : (Sq I)ˣ) (R : Submodule ℂ (Sq J)) :=
  Module.Dual ℂ (((q.exchange s).pulled (q.lie I) R) ⧸ (q.exchange s).overlap (q.lie I) R)

def dualAction (hR : ∀ x D, D ∈ R → residualAd (b.m x) D ∈ R) (x : Γ) :
    Module.End ℂ (QuotDual q s R) :=
  ((q.exchange s).descend _ _ _ (q.preserves (g x) (b.m x) s R (b.isometry x) (hR x))).dualMap

theorem dualAction_grades (x : Γ) (p : q.Grades I) :
    b.dualAction g s R hR x (q.gradesEquiv s R p) = q.gradesEquiv s R (q.action (g x) (b.m x) p) :=
  q.intertwine _ _ s R (b.isometry x) (hR x) p

def dualRep (hR : ∀ x D, D ∈ R → residualAd (b.m x) D ∈ R) :
    Representation ℂ Γ (QuotDual q s R) where
  toFun := b.dualAction g s R hR
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := (q.gradesEquiv s R).surjective z
    rw [dualAction_grades, map_one, map_one, action_one]; rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := (q.gradesEquiv s R).surjective z
    rw [Module.End.mul_apply, dualAction_grades, dualAction_grades, dualAction_grades,
      map_mul, map_mul, action_mul]

def split : QuotDual q s R ≃ₗ[ℂ] coindV (MonoidHom.id Γ) (mixed g b.m) × square I (-q.ε) :=
  (q.gradesEquiv s R).symm.trans ((trivialInd (mixed g b.m)).prodCongr (LinearEquiv.refl ℂ _))

theorem split_action (x : Γ) (z : QuotDual q s R) :
    b.split g s R (b.dualRep g s R hR x z) =
      (coind (MonoidHom.id Γ) (mixed g b.m) x (b.split g s R z).1,
       congrSquare (g x).val (b.split g s R z).2) := by
  obtain ⟨p,rfl⟩ := (q.gradesEquiv s R).surjective z
  change b.split g s R (b.dualAction g s R hR x _) = _
  rw [dualAction_grades]
  simp only [split, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.prodCongr_apply]
  exact Prod.ext (trivialInd_action (mixed g b.m) x p.1) rfl

end Standard
end Form

/-- Classical square signs, stated in terms of the symmetry of the residual form. -/
def Family.formSign : Family → ℂ
  | .oddSO | .evenU => -1
  | _ => 1

theorem Family.pinned_sign (f : Family) (r : ℕ) (hu : f.unitary = true) :
    (Unitary.pinned (f.residual r)).ε = f.formSign := by
  change (-1 : ℂ) ^ (f.residual r + 1) = _
  cases f <;> simp [Family.unitary, Family.formSign, Family.residual, pow_succ, pow_mul] at *

theorem Family.square_signs :
    -Family.oddSO.formSign = 1 ∧ -Family.sp.formSign = -1 ∧
    -Family.evenSO.formSign = -1 ∧ -Family.outerD.formSign = -1 ∧
    -Family.evenU.formSign = 1 ∧ -Family.oddU.formSign = -1 := by
  simp [Family.formSign]

end Langlands.Endoscopy.ClassicalReflection
