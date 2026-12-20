import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Complex.Basic

/-! # Conjugating the radical and removing the intersection in three blocks -/
noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection
open Matrix Sum
open scoped Matrix

variable {I J : Type}
abbrev Mat (I J : Type) := Matrix I J ℂ
abbrev Sq (I : Type) := Mat I I
abbrev Ambient (I J : Type) := Sq (I ⊕ J ⊕ I)
abbrev Triple (I J : Type) := Mat J I × Mat I J × Sq I

section Blocks
variable (a : Sq I) (b : Mat I J) (c : Sq I) (d : Mat J I) (e : Sq J) (f : Mat J I)
  (g : Sq I) (h : Mat I J) (i : Sq I)

def block : Ambient I J := Matrix.of fun x y => match x,y with
  | inl l, inl r => a l r
  | inl l, inr (inl r) => b l r
  | inl l, inr (inr r) => c l r
  | inr (inl l), inl r => d l r
  | inr (inl l), inr (inl r) => e l r
  | inr (inl l), inr (inr r) => f l r
  | inr (inr l), inl r => g l r
  | inr (inr l), inr (inl r) => h l r
  | inr (inr l), inr (inr r) => i l r

theorem block_transpose : (block a b c d e f g h i)ᵀ =
    block aᵀ dᵀ gᵀ bᵀ eᵀ hᵀ cᵀ fᵀ iᵀ := by
  ext (x|x|x) (y|y|y) <;> rfl

theorem block_smul (z : ℂ) : z • block a b c d e f g h i =
    block (z • a) (z • b) (z • c) (z • d) (z • e) (z • f) (z • g) (z • h) (z • i) := by
  ext (x|x|x) (y|y|y) <;> rfl

theorem block_neg : -block a b c d e f g h i =
    block (-a) (-b) (-c) (-d) (-e) (-f) (-g) (-h) (-i) := by
  ext (x|x|x) (y|y|y) <;> rfl

@[simp] theorem block_zero : (block 0 0 0 0 0 0 0 0 0 : Ambient I J) = 0 := by
  ext (x|x|x) (y|y|y) <;> rfl

@[simp] theorem block_one [DecidableEq I] [DecidableEq J] :
    (block 1 0 0 0 1 0 0 0 1 : Ambient I J) = 1 := by
  ext (x|x|x) (y|y|y) <;> simp [block, Matrix.one_apply]

variable (a' : Sq I) (b' : Mat I J) (c' : Sq I) (d' : Mat J I) (e' : Sq J) (f' : Mat J I)
  (g' : Sq I) (h' : Mat I J) (i' : Sq I)

theorem block_inj : block a b c d e f g h i = block a' b' c' d' e' f' g' h' i' ↔
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' ∧ i = i' := by
  constructor
  · intro he
    refine ⟨congrArg (fun X : Ambient I J => X.submatrix inl inl) he,
      congrArg (fun X : Ambient I J => X.submatrix inl (inr ∘ inl)) he,
      congrArg (fun X : Ambient I J => X.submatrix inl (inr ∘ inr)) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inl) inl) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inl) (inr ∘ inl)) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inl) (inr ∘ inr)) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inr) inl) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inr) (inr ∘ inl)) he,
      congrArg (fun X : Ambient I J => X.submatrix (inr ∘ inr) (inr ∘ inr)) he⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem block_add : block a b c d e f g h i + block a' b' c' d' e' f' g' h' i' =
    block (a+a') (b+b') (c+c') (d+d') (e+e') (f+f') (g+g') (h+h') (i+i') := by
  ext (x|x|x) (y|y|y) <;> rfl

theorem block_mul [Fintype I] [Fintype J] :
    block a b c d e f g h i * block a' b' c' d' e' f' g' h' i' =
    block (a*a'+(b*d'+c*g')) (a*b'+(b*e'+c*h')) (a*c'+(b*f'+c*i'))
      (d*a'+(e*d'+f*g')) (d*b'+(e*e'+f*h')) (d*c'+(e*f'+f*i'))
      (g*a'+(h*d'+i*g')) (g*b'+(h*e'+i*h')) (g*c'+(h*f'+i*i')) := by
  ext (x|x|x) (y|y|y) <;>
    simp only [block, Matrix.mul_apply, Fintype.sum_sum_type, of_apply, Matrix.add_apply]
end Blocks

def lower (x : Triple I J) (D : Sq J) : Ambient I J := block 0 0 0 x.1 D 0 x.2.2 x.2.1 0

def upper (x : Triple I J) (D : Sq J) : Ambient I J := block 0 x.2.1 x.2.2 0 D x.1 0 0 0

def readLower : Ambient I J →ₗ[ℂ] Triple I J where
  toFun X := (of fun j i => X (inr (inl j)) (inl i), of fun i j => X (inr (inr i)) (inr (inl j)),
    of fun i j => X (inr (inr i)) (inl j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem read_lower (x : Triple I J) (D : Sq J) : readLower (lower x D) = x := rfl
@[simp] theorem read_upper (x : Triple I J) (D : Sq J) : readLower (upper x D) = 0 := rfl

/-- `L` is the infinitesimal isometry condition (or all matrices), `R` the
residual nilradical, zero for the maximal step. -/
def radical (L : Submodule ℂ (Ambient I J)) (R : Submodule ℂ (Sq J)) :
    Submodule ℂ (Ambient I J) where
  carrier := {X | ∃ x D, upper x 0 ∈ L ∧ D ∈ R ∧ X = upper x D}
  zero_mem' := by
    refine ⟨0, 0, ?_, R.zero_mem, ?_⟩ <;> simp [upper]
  add_mem' := by
    rintro _ _ ⟨x,D,hx,hD,rfl⟩ ⟨y,E,hy,hE,rfl⟩
    refine ⟨x+y, D+E, ?_, R.add_mem hD hE, ?_⟩
    · simpa [upper, block_add] using L.add_mem hx hy
    · simp [upper, block_add]
  smul_mem' := by
    rintro z _ ⟨x,D,hx,hD,rfl⟩
    refine ⟨z • x,z • D, ?_,R.smul_mem z hD, ?_⟩
    · simpa [upper, block_smul] using L.smul_mem z hx
    · simp [upper, block_smul]

def coordinates (L : Submodule ℂ (Ambient I J)) : Submodule ℂ (Triple I J) where
  carrier := {x | lower x 0 ∈ L}
  zero_mem' := by simp [lower]
  add_mem' := by
    intro x y hx hy
    change lower x 0 ∈ L at hx
    change lower y 0 ∈ L at hy
    change lower (x+y) 0 ∈ L
    simpa [lower, block_add] using L.add_mem hx hy
  smul_mem' := by
    intro z x hx
    change lower x 0 ∈ L at hx
    change lower (z • x) 0 ∈ L
    simpa [lower, block_smul] using L.smul_mem z hx


variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- The two wing identifications can include the reversal permutation and pinning signs. -/
structure Exchange (I : Type) [Fintype I] [DecidableEq I] where
  U : (Sq I)ˣ
  V : (Sq I)ˣ

namespace Exchange
variable (w : Exchange I)

def matrix (J : Type) [Fintype J] [DecidableEq J] : (Ambient I J)ˣ where
  val := block 0 0 w.U.val 0 1 0 w.V.val 0 0
  inv := block 0 0 ↑(w.V⁻¹) 0 1 0 ↑(w.U⁻¹) 0 0
  val_inv := by simp [block_mul]
  inv_val := by simp [block_mul]

def ad (J : Type) [Fintype J] [DecidableEq J] : Ambient I J ≃ₗ[ℂ] Ambient I J :=
  { toFun := fun X => ↑(w.matrix J) * X * ↑(w.matrix J)⁻¹
    invFun := fun X => ↑(w.matrix J)⁻¹ * X * ↑(w.matrix J)
    map_add' := by intros; simp [mul_add, add_mul]
    map_smul' := by intros; simp
    left_inv := by intro X; simp [mul_assoc]
    right_inv := by intro X; simp [mul_assoc] }

def forward (x : Triple I J) : Triple I J :=
  (x.1 * w.V.inv, w.U.val * x.2.1, w.U.val * x.2.2 * w.V.inv)

def backward (x : Triple I J) : Triple I J :=
  (x.1 * w.V.val, w.U.inv * x.2.1, w.U.inv * x.2.2 * w.V.val)

theorem ad_lower (x : Triple I J) (D : Sq J) :
    w.ad J (lower x D) = upper (w.forward x) D := by
  change (w.matrix J).val * _ * (w.matrix J).inv = _
  simp [matrix, lower, upper, block_mul, forward]

theorem inv_upper (x : Triple I J) (D : Sq J) :
    (w.ad J).symm (upper x D) = lower (w.backward x) D := by
  change (w.matrix J).inv * _ * (w.matrix J).val = _
  simp [matrix, lower, upper, block_mul, backward]

variable (L : Submodule ℂ (Ambient I J)) (R : Submodule ℂ (Sq J))

def pulled := (radical L R).comap (w.ad J).toLinearMap

variable (hw : ∀ X, w.ad J X ∈ L ↔ X ∈ L)
include hw in
theorem mem_pulled (X : Ambient I J) : X ∈ w.pulled L R ↔
    ∃ x D, x ∈ coordinates L ∧ D ∈ R ∧ X = lower x D := by
  change w.ad J X ∈ radical L R ↔ _
  constructor
  · rintro ⟨y,D,hy,hD,hX⟩
    refine ⟨w.backward y,D,?_,hD,?_⟩
    · change lower (w.backward y) 0 ∈ L
      rw [← w.inv_upper, ← hw, LinearEquiv.apply_symm_apply]
      exact hy
    · rw [← w.inv_upper, ← hX, LinearEquiv.symm_apply_apply]
  · rintro ⟨x,D,hx,hD,rfl⟩
    refine ⟨w.forward x,D,?_,hD,w.ad_lower x D⟩
    rw [← w.ad_lower, hw]
    exact hx

/-- Intersection with the original radical as a submodule of the pulled-back one. -/
def overlap := (radical L R).comap (w.pulled L R).subtype

include hw in
theorem read_mem (X : w.pulled L R) : readLower X.val ∈ coordinates L := by
  obtain ⟨x,D,hx,_,hX⟩ := (w.mem_pulled L R hw _).mp X.property
  rwa [hX, read_lower]

def project (hw : ∀ X, w.ad J X ∈ L ↔ X ∈ L) : w.pulled L R →ₗ[ℂ] coordinates L :=
  (readLower.comp (w.pulled L R).subtype).codRestrict _ (w.read_mem L R hw)

@[simp] theorem project_val (hw : ∀ X, w.ad J X ∈ L ↔ X ∈ L) (X : w.pulled L R) :
    (w.project L R hw X).val = readLower X.val := rfl

include hw in
theorem project_surjective : Function.Surjective (w.project L R hw) := by
  intro x
  exact ⟨⟨lower x.val 0, (w.mem_pulled L R hw _).mpr ⟨_,_,x.property,R.zero_mem,rfl⟩⟩,rfl⟩

include hw in
theorem ker_project : LinearMap.ker (w.project L R hw) = w.overlap L R := by
  ext X
  rw [LinearMap.mem_ker, Subtype.ext_iff, project_val]
  change readLower X.val = 0 ↔ X.val ∈ radical L R
  constructor
  · obtain ⟨x,D,_,hD,hX⟩ := (w.mem_pulled L R hw _).mp X.property
    rw [hX, read_lower]
    rintro rfl
    exact ⟨0,D,by simp [upper],hD,rfl⟩
  · rintro ⟨y,D,_,_,hX⟩
    rw [hX, read_upper]

/-- Block coordinates on the actual quotient by the intersection. -/
def quotient (hw : ∀ X, w.ad J X ∈ L ↔ X ∈ L) :
    ((w.pulled L R) ⧸ w.overlap L R) ≃ₗ[ℂ] coordinates L :=
  (Submodule.quotEquivOfEq _ _ (w.ker_project L R hw).symm).trans
    ((w.project L R hw).quotKerEquivOfSurjective (w.project_surjective L R hw))

include hw in
theorem quotient_mk (X : w.pulled L R) :
    w.quotient L R hw (Submodule.Quotient.mk X) = w.project L R hw X := rfl


/-- The representative with zero residual component. -/
def sectionRep (hw : ∀ X, w.ad J X ∈ L ↔ X ∈ L) (x : coordinates L) : w.pulled L R :=
  ⟨lower x.val 0, (w.mem_pulled L R hw _).mpr ⟨_,_,x.property,R.zero_mem,rfl⟩⟩

include hw in
theorem quotient_section (x : coordinates L) :
    (w.quotient L R hw).symm x = Submodule.Quotient.mk (w.sectionRep L R hw x) := by
  apply (w.quotient L R hw).injective
  rw [LinearEquiv.apply_symm_apply]
  rfl

variable (T : Module.End ℂ (Ambient I J))

/-- The two invariant-subspace conditions for descent. -/
structure Preserves : Prop where
  space : ∀ X ∈ w.pulled L R, T X ∈ w.pulled L R
  intersection : ∀ X ∈ w.pulled L R, X ∈ radical L R → T X ∈ radical L R

def descend (h : w.Preserves L R T) : Module.End ℂ ((w.pulled L R) ⧸ w.overlap L R) :=
  (w.overlap L R).mapQ (w.overlap L R) (T.restrict h.space)
    (fun X hX => h.intersection X X.property hX)

include hw in
/-- A matrix calculation on lower representatives suffices to descend. -/
theorem preserves_of_lower (A : Triple I J → Triple I J) (B : Sq J → Sq J)
    (h : ∀ x D, T (lower x D) = lower (A x) (B D))
    (ha : ∀ x ∈ coordinates L, A x ∈ coordinates L) (hz : A 0 = 0)
    (hb : ∀ D ∈ R, B D ∈ R) : w.Preserves L R T := by
  constructor
  · intro X hX
    obtain ⟨x,D,hx,hD,rfl⟩ := (w.mem_pulled L R hw _).mp hX
    exact (w.mem_pulled L R hw _).mpr ⟨_,_,ha _ hx,hb _ hD,h x D⟩
  · intro X hX hU
    obtain ⟨x,D,_,hD,rfl⟩ := (w.mem_pulled L R hw _).mp hX
    obtain ⟨y,E,_,_,he⟩ := hU
    have hx : x = 0 := congrArg readLower he
    rw [h, hx, hz]
    exact ⟨0,_,by simp [upper],hb _ hD,rfl⟩

include hw in
/-- Apply to the **inverse** ambient action for the contragredient. This tests
an intertwining identity on every representative of the zero-residual section. -/
theorem dual_test (h : w.Preserves L R T) (u v : Module.Dual ℂ (coordinates L))
    (hu : ∀ x : coordinates L,
      u (w.project L R hw ⟨T (lower x.val 0), h.space _ (w.sectionRep L R hw x).property⟩) = v x) :
    (w.descend L R T h).dualMap ((w.quotient L R hw).dualMap u) =
      (w.quotient L R hw).dualMap v := by
  apply LinearMap.ext
  intro q
  obtain ⟨x,rfl⟩ := (w.quotient L R hw).symm.surjective q
  rw [w.quotient_section L R hw]
  exact hu x

end Exchange
end Langlands.Endoscopy.ClassicalReflection
