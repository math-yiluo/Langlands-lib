import Langlands.Endoscopy.Classical.ReflectionUnitary
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.GroupTheory.Index

/-! # Induction and tensor induction in the reflection quotient -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Representation
open scoped Classical

variable {Γ : Type*} [Group Γ] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Standard times dual standard, in rectangular matrix coordinates. -/
def mixed (g : Γ →* (Sq I)ˣ) (m : Γ →* (Sq J)ˣ) : Representation ℂ Γ (Mat I J) where
  toFun x :=
    { toFun := fun P => (g x).val * P * (m x).inv
      map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; simp }
  map_one' := by ext P i j; simp
  map_mul' x y := by
    apply LinearMap.ext
    intro P
    change (g (x*y)).val * P * (m (x*y)).inv = (g x).val * ((g y).val * P * (m y).inv) * (m x).inv
    rw [map_mul, map_mul]
    change ((g x).val * (g y).val) * P * ((m y).inv * (m x).inv) = _
    simp only [Matrix.mul_assoc]

/-- In the trivial extension, the same induction convention reduces to evaluation at one. -/
def trivialInd {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Γ V) :
    V ≃ₗ[ℂ] coindV (MonoidHom.id Γ) ρ where
  toFun v := ⟨fun x => ρ x v, fun h x => by simp⟩
  invFun f := f.val 1
  left_inv v := by simp
  right_inv f := by
    apply Subtype.ext
    funext x
    simpa using (f.property x 1).symm
  map_add' := by intros; apply Subtype.ext; funext x; simp
  map_smul' := by intros; apply Subtype.ext; funext x; simp

theorem trivialInd_action {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Γ V) (x : Γ) (v : V) :
    trivialInd ρ (ρ x v) = coind (MonoidHom.id Γ) ρ x (trivialInd ρ v) := by
  apply Subtype.ext
  funext y
  change ρ y (ρ x v) = ρ (y*x) v
  rw [map_mul]; rfl

namespace Unitary

/-- The three Levi coordinates of a parameter with the quadratic Weil action. -/
structure Cocycle (H : Subgroup Γ) (I : Type) [Fintype I] [DecidableEq I] (q : Form J) where
  index : H.index = 2
  g : Γ → (Sq I)ˣ
  m : Γ → (Sq J)ˣ
  u : Γ → (Sq I)ˣ
  one : g 1 = 1 ∧ m 1 = 1 ∧ u 1 = 1
  inside : ∀ x ∈ H, ∀ y, g (x*y) = g x * g y ∧ m (x*y) = m x * m y ∧ u (x*y) = u x * u y
  outside : ∀ x ∉ H, ∀ y, g (x*y) = g x * u y ∧
    m (x*y) = m x * conjugate q (m y) ∧ u (x*y) = u x * g y

namespace Cocycle
variable {H : Subgroup Γ} {q : Form J} (a : Cocycle H I q)

def first : H →* (Sq I)ˣ where
  toFun x := a.g x
  map_one' := a.one.1
  map_mul' x y := (a.inside x x.property y).1

def middle : H →* (Sq J)ˣ where
  toFun x := a.m x
  map_one' := a.one.2.1
  map_mul' x y := (a.inside x x.property y).2.1

abbrev factor := mixed a.first a.middle

def act (x : Γ) (p : Grades I J) : Grades I J :=
  action q (a.g x) (a.m x) (a.u x) (if x ∈ H then p else flip q p)

theorem act_one (p : Grades I J) : a.act 1 p = p := by
  rw [act, ite_eq_left H.one_mem, a.one.1, a.one.2.1, a.one.2.2, action_one]

theorem act_mul (x y : Γ) (p : Grades I J) : a.act (x*y) p = a.act x (a.act y p) := by
  unfold act
  by_cases hx : x ∈ H
  · obtain ⟨hg,hm,hu⟩ := a.inside x hx y
    simp only [Subgroup.mul_mem_iff_of_index_two a.index, hx, true_iff, ite_true,
      hg, hm, hu, action_mul]
  · obtain ⟨hg,hm,hu⟩ := a.outside x hx y
    rw [ite_eq_right hx, flip_action, hg, hm, hu, action_mul]
    by_cases hy : y ∈ H <;>
      simp [Subgroup.mul_mem_iff_of_index_two a.index, hx, hy, flip_twice q p]

def rep : Representation ℂ Γ (Grades I J) where
  toFun x :=
    { toFun := a.act x
      map_add' := by
        intro p r
        by_cases hx : x ∈ H <;> simp [act, action, hx, flip, Matrix.mul_add, Matrix.add_mul, smul_add]
      map_smul' := by
        intro z p
        by_cases hx : x ∈ H <;> simp [act, action, hx, flip, smul_comm _ z] }
  map_one' := LinearMap.ext a.act_one
  map_mul' x y := LinearMap.ext (a.act_mul x y)

/-- The first mixed block of the translates is an equivariant function. -/
def orbit (p : Grades I J) : coindV H.subtype a.factor :=
  ⟨fun x => (a.act x p).1, by
    intro h x
    change (a.act (h.val*x) p).1 = _
    rw [a.act_mul, act, ite_eq_left h.property]
    rfl⟩

theorem orbit_act (x : Γ) (p : Grades I J) :
    a.orbit (a.act x p) = coind H.subtype a.factor x (a.orbit p) := by
  apply Subtype.ext
  funext y
  exact congrArg Prod.fst (a.act_mul y x p).symm

variable (t : Γ) (ht : t ∉ H)

include ht in
theorem coind_ext {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ H V}
    (hi : H.index = 2) {f f' : coindV H.subtype ρ}
    (h1 : f.val 1 = f'.val 1) (ht' : f.val t = f'.val t) : f = f' := by
  apply Subtype.ext
  funext x
  have e (h : H) (y : Γ) (hy : f.val y = f'.val y) : f.val (h.val*y) = f'.val (h.val*y) :=
    (f.property h y).trans ((congrArg (ρ h) hy).trans (f'.property h y).symm)
  by_cases hx : x ∈ H
  · simpa using e ⟨x,hx⟩ 1 h1
  · have hx' : x*t⁻¹ ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two hi, H.inv_mem_iff]; simp [hx,ht]
    simpa using e ⟨x*t⁻¹,hx'⟩ t ht'

def extract (p : Grades I J) : coindV H.subtype a.factor × Sq I :=
  (a.orbit p, p.2.2 * (a.g t).valᵀ)

def assemble (v : coindV H.subtype a.factor × Sq I) : Grades I J :=
  (v.1.val 1, (a.g t).inv * v.1.val t * (a.m t).val, v.2 * (a.g t).invᵀ)

include ht in
theorem assemble_extract (p : Grades I J) : a.assemble t (a.extract t p) = p := by
  simp only [assemble, extract, orbit, act_one]
  simp only [act, ite_eq_right ht, action, flip]
  rw [← Matrix.mul_assoc (a.g t).inv, ← Matrix.mul_assoc (a.g t).inv, Units.inv_val,
    Matrix.one_mul, Matrix.mul_assoc, Units.inv_val, Matrix.mul_one, Matrix.mul_assoc,
    ← transpose_mul, Units.inv_val, transpose_one, Matrix.mul_one]

include ht in
theorem extract_assemble (v : coindV H.subtype a.factor × Sq I) : a.extract t (a.assemble t v) = v := by
  apply Prod.ext
  · apply coind_ext t ht a.index
    · exact congrArg Prod.fst (a.act_one _)
    · change (a.act t _).1 = _
      simp only [act, ite_eq_right ht, action, flip, assemble]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.val_inv, Matrix.one_mul,
        Matrix.mul_assoc, Units.val_inv, Matrix.mul_one]
  · simp only [extract, assemble, Matrix.mul_assoc, ← transpose_mul, Units.val_inv,
      transpose_one, Matrix.mul_one]

/-- Normalize the second outer factor using the chosen representative. -/
def grades (ht : t ∉ H) : Grades I J ≃ₗ[ℂ] coindV H.subtype a.factor × Sq I where
  toFun := a.extract t
  invFun := a.assemble t
  left_inv := a.assemble_extract t ht
  right_inv := a.extract_assemble t ht
  map_add' := by
    intro p r
    apply Prod.ext
    · apply Subtype.ext
      funext x
      exact congrArg Prod.fst (map_add (a.rep x) p r)
    · simp [extract, Matrix.add_mul]
  map_smul' := by
    intro z p
    apply Prod.ext
    · apply Subtype.ext
      funext x
      exact congrArg Prod.fst (map_smul (a.rep x) z p)
    · simp [extract]

end Cocycle

/-- Tensor induction, using the cosets represented by one and t. -/
def asai {H : Subgroup Γ} (hi : H.index = 2) (t : Γ) (ht : t ∉ H)
    (δ : ℂ) (g : H →* (Sq I)ˣ) (x : Γ) (Z : Sq I) : Sq I :=
  if hx : x ∈ H then
    (g ⟨x,hx⟩).val * Z * (g ⟨t*x*t⁻¹, by
      simp [Subgroup.mul_mem_iff_of_index_two hi, ht, hx]⟩).valᵀ
  else
    (g ⟨x*t⁻¹, by simp [Subgroup.mul_mem_iff_of_index_two hi, ht, hx]⟩).val *
      (δ • Zᵀ) * (g ⟨t*x, by simp [Subgroup.mul_mem_iff_of_index_two hi, ht, hx]⟩).valᵀ

namespace Cocycle
variable {H : Subgroup Γ} {q : Form J} (a : Cocycle H I q) (t : Γ) (ht : t ∉ H)

theorem asai_act (x : Γ) (p : Grades I J) :
    (a.act x p).2.2 * (a.g t).valᵀ =
      asai a.index t ht (-q.ε) a.first x (p.2.2 * (a.g t).valᵀ) := by
  by_cases hx : x ∈ H
  · have h : a.g (t*x*t⁻¹) * a.g t = a.g t * a.u x := by
      rw [← (a.inside _ (by simp [Subgroup.mul_mem_iff_of_index_two a.index,ht,hx] : t*x*t⁻¹ ∈ H) t).1,
        inv_mul_cancel_right, (a.outside t ht x).1]
    simp only [act, ite_eq_left hx, action, asai, dite_eq_left hx, first, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Matrix.mul_assoc _ (a.u x).valᵀ, ← transpose_mul, ← Units.val_mul, ← h,
      Units.val_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  · have h : a.g (x*t⁻¹) * a.g t = a.g x := by
      rw [← (a.inside _ (by simp [Subgroup.mul_mem_iff_of_index_two a.index,ht,hx] : x*t⁻¹ ∈ H) t).1,
        inv_mul_cancel_right]
    simp only [act, ite_eq_right hx, action, flip, asai, dite_eq_right hx, first, MonoidHom.coe_mk,
      OneHom.coe_mk, (a.outside t ht x).1, Units.val_mul, transpose_mul, transpose_transpose]
    have hval := congrArg Units.val h
    rw [Units.val_mul] at hval
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, hval]

theorem grades_act (x : Γ) (p : Grades I J) :
    a.grades t ht (a.act x p) =
      (coind H.subtype a.factor x (a.grades t ht p).1,
        asai a.index t ht (-q.ε) a.first x (a.grades t ht p).2) :=
  Prod.ext (a.orbit_act x p) (a.asai_act t ht x p)

def pureRep (t : Γ) (ht : t ∉ H) : Representation ℂ Γ (Sq I) where
  toFun x :=
    { toFun := asai a.index t ht (-q.ε) a.first x
      map_add' := by
        intro Z Y
        unfold asai
        split <;> simp [Matrix.add_mul, Matrix.mul_add, smul_add]
      map_smul' := by
        intro z Z
        unfold asai
        split <;> simp [smul_comm _ z] }
  map_one' := by
    apply LinearMap.ext
    intro Z
    obtain ⟨p,hp⟩ := (a.grades t ht).surjective (0,Z)
    have h := congrArg Prod.snd (a.grades_act t ht 1 p)
    rw [a.act_one, hp] at h
    exact h.symm
  map_mul' x y := by
    apply LinearMap.ext
    intro Z
    obtain ⟨p,hp⟩ := (a.grades t ht).surjective (0,Z)
    have h := congrArg Prod.snd (a.grades_act t ht (x*y) p)
    rw [a.act_mul, grades_act, grades_act, hp] at h
    exact h.symm

variable (w : Exchange I) (R : Submodule ℂ (Sq J))
  (hm : ∀ x D, D ∈ R → residualAd (a.m x) D ∈ R)
  (hθ : ∀ D ∈ R, residualTheta q D ∈ R)

abbrev QuotDual (J : Type) [Fintype J] [DecidableEq J] (w : Exchange I) (R : Submodule ℂ (Sq J)) :=
  Module.Dual ℂ ((w.pulled (full I J) R) ⧸ w.overlap (full I J) R)

/-- Contragredient on the actual quotient. The inverse Weil action follows inverse
conjugation on the original Lie algebra and hence precedes it on the dual. -/
def dualAction (hm : ∀ x D, D ∈ R → residualAd (a.m x) D ∈ R)
    (hθ : ∀ D ∈ R, residualTheta q D ∈ R) (x : Γ) : Module.End ℂ (QuotDual J w R) :=
  (w.descend _ _ _ (preserves w R (a.g x) (a.m x) (a.u x) (hm x))).dualMap.comp
    (if x ∈ H then LinearMap.id else (w.descend _ _ _ (theta_preserves q w R hθ)).dualMap)

theorem dualAction_grades (x : Γ) (p : Grades I J) :
    a.dualAction w R hm hθ x (gradesEquiv q w R p) = gradesEquiv q w R (a.act x p) := by
  by_cases hx : x ∈ H
  · simp only [dualAction, ite_eq_left hx, LinearMap.comp_apply, LinearMap.id_apply, act]
    exact intertwine q w R _ _ _ (hm x) p
  · simp only [dualAction, ite_eq_right hx, LinearMap.comp_apply, act]
    rw [intertwine_theta q w R hθ]
    exact intertwine q w R _ _ _ (hm x) _

def dualRep (hm : ∀ x D, D ∈ R → residualAd (a.m x) D ∈ R)
    (hθ : ∀ D ∈ R, residualTheta q D ∈ R) : Representation ℂ Γ (QuotDual J w R) where
  toFun := a.dualAction w R hm hθ
  map_one' := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := (gradesEquiv q w R).surjective z
    rw [dualAction_grades, act_one]; rfl
  map_mul' x y := by
    apply LinearMap.ext
    intro z
    obtain ⟨p,rfl⟩ := (gradesEquiv q w R).surjective z
    rw [Module.End.mul_apply, dualAction_grades, dualAction_grades, dualAction_grades, act_mul]

def split (t : Γ) (ht : t ∉ H) (w : Exchange I) (R : Submodule ℂ (Sq J)) : QuotDual J w R ≃ₗ[ℂ] coindV H.subtype a.factor × Sq I :=
  (gradesEquiv q w R).symm.trans (a.grades t ht)

theorem split_action (x : Γ) (z : QuotDual J w R) :
    a.split t ht w R (a.dualRep w R hm hθ x z) =
      (coind H.subtype a.factor x (a.split t ht w R z).1,
        asai a.index t ht (-q.ε) a.first x (a.split t ht w R z).2) := by
  obtain ⟨p,rfl⟩ := (gradesEquiv q w R).surjective z
  change a.split t ht w R (a.dualAction w R hm hθ x _) = _
  rw [dualAction_grades]
  simp only [split, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, grades_act]

end Cocycle
end Unitary
end Langlands.Endoscopy.ClassicalReflection
