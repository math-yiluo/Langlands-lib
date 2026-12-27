import Langlands.Endoscopy.Real.ProductRealRotationQuotient
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm

/-! # Centralizer of a sign element for the split orthogonal form -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

variable {ι : Type*} [DecidableEq ι]

local notation "M" => Matrix (ι × Bool) (ι × Bool) ℂ

/-- The Gram matrix in the isotropic basis of each plane. -/
def axisForm (ι : Type*) [DecidableEq ι] : Matrix (ι × Bool) (ι × Bool) ℂ :=
  Matrix.of fun i j => if oppositeAxis i = j then 1 else 0

omit [DecidableEq ι] in
private theorem opposite_eq (i j : ι × Bool) : oppositeAxis i = j ↔ i = oppositeAxis j := by
  constructor <;> rintro rfl <;> simp

theorem axisForm_symm : (axisForm ι).IsSymm := by
  ext i j
  simp only [axisForm,transpose_apply,of_apply,opposite_eq j i,eq_comm (a := j)]

variable [Fintype ι]

theorem axisForm_mul (X : M) (i j : ι × Bool) :
    (axisForm ι * X) i j = X (oppositeAxis i) j := by
  simp [Matrix.mul_apply,axisForm]

theorem mul_axisForm (X : M) (i j : ι × Bool) :
    (X * axisForm ι) i j = X i (oppositeAxis j) := by
  simp [Matrix.mul_apply,axisForm,opposite_eq]

theorem axisForm_square : axisForm ι * axisForm ι = 1 := by
  ext i j
  rw [axisForm_mul]
  simp [axisForm,Matrix.one_apply]

theorem splitSkew_eq : splitSkew ι = skewAdjointMatricesSubmodule (axisForm ι) := by
  ext X
  rw [mem_skewAdjointMatricesSubmodule,Matrix.IsSkewAdjoint,Matrix.IsAdjointPair]
  constructor
  · intro h
    ext i j
    rw [mul_axisForm,axisForm_mul,transpose_apply,neg_apply,h (oppositeAxis j) i,oppositeAxis_twice]
  · intro h i j
    have he := congrArg (fun A : M => A j (oppositeAxis i)) h
    change (Xᵀ * axisForm ι) j (oppositeAxis i) = (axisForm ι * -X) j (oppositeAxis i) at he
    rw [mul_axisForm,axisForm_mul,transpose_apply,oppositeAxis_twice,Matrix.neg_apply] at he
    exact he

variable (t : ι → ℂˣ) (u : ι → ℤˣ)

/-- The split torus on the axes, with inverse eigenvalues in each plane. -/
def axisDiagonal : M := diagonal (fun i => (axisValue (t i.1) i.2).val)

theorem axisDiagonal_det : (axisDiagonal t).det = 1 := by
  rw [axisDiagonal,det_diagonal,Fintype.prod_prod_type]
  apply Finset.prod_eq_one
  intro i _
  simp [axisValue]

theorem axisDiagonal_isometry :
    (axisDiagonal t)ᵀ * axisForm ι * axisDiagonal t = axisForm ι := by
  ext i j
  rw [axisDiagonal,diagonal_transpose,mul_diagonal,diagonal_mul]
  by_cases h : oppositeAxis i = j
  · subst j
    rcases i with ⟨i,b⟩
    cases b <;> simp [axisForm,oppositeAxis,axisValue]
  · simp [axisForm,h]

theorem axisDiagonal_conj (X : splitSkew ι) :
    (skewAction t X).val = axisDiagonal t * X.val * axisDiagonal t⁻¹ := by
  ext i j
  rw [axisDiagonal,axisDiagonal,mul_diagonal,diagonal_mul]
  change (axisValue (t i.1) i.2 / axisValue (t j.1) j.2).val * X.val i j = _
  have hinv : axisValue (t⁻¹ j.1) j.2 = (axisValue (t j.1) j.2)⁻¹ := by
    cases j.2 <;> simp [axisValue]
  rw [hinv,div_eq_mul_inv,Units.val_mul,mul_right_comm]

/-- Act by the same prescribed sign on the two axes of each plane. -/
def signElement : M := diagonal (fun i => ((u i.1 : ℤ) : ℂ))

omit [Fintype ι] in
theorem signElement_eq : signElement u = axisDiagonal (fun i =>
    if u i = 1 then (1 : ℂˣ) else -1) := by
  unfold signElement axisDiagonal
  congr 1
  funext i
  rcases i with ⟨i,b⟩
  rcases Int.units_eq_one_or (u i) with h|h <;> cases b <;> simp [h,axisValue]

theorem signElement_special : (signElement u)ᵀ * axisForm ι * signElement u = axisForm ι ∧
    (signElement u).det = 1 := by
  rw [signElement_eq]
  exact ⟨axisDiagonal_isometry _,axisDiagonal_det _⟩

/-- Skew endomorphisms commuting with the orthogonal sign element. -/
def signCentralizer : Submodule ℂ (splitSkew ι) where
  carrier := {X | signElement u * X.val = X.val * signElement u}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    change signElement u * (X.val + Y.val) = (X.val + Y.val) * signElement u
    rw [mul_add,add_mul,hX,hY]
  smul_mem' := by
    intro c X hX
    change signElement u * (c • X.val) = (c • X.val) * signElement u
    rw [mul_smul_comm,smul_mul_assoc,hX]

theorem signCentralizer_eq : signCentralizer u = blockDiagonal u := by
  apply Submodule.ext
  intro X
  rw [mem_blockDiagonal_iff]
  change signElement u * X.val = X.val * signElement u ↔ _
  constructor
  · intro h i j hij
    have he := congrArg (fun A : M => A i j) h
    simp only [signElement,diagonal_mul,mul_diagonal] at he
    have hn : ((u i.1 : ℤ) : ℂ) ≠ ((u j.1 : ℤ) : ℂ) := by
      exact_mod_cast (show (u i.1 : ℤ) ≠ (u j.1 : ℤ) from fun h => hij (Units.ext h))
    rw [mul_comm (X.val i j)] at he
    exact (mul_eq_mul_right_iff.mp he).resolve_left hn
  · intro h
    ext i j
    rw [signElement,diagonal_mul,mul_diagonal]
    by_cases hij : u i.1 = u j.1
    · rw [hij,mul_comm]
    · rw [h i j hij,mul_zero,zero_mul]

theorem signCentralizer_stable : signCentralizer u ≤ (signCentralizer u).comap (skewAction t) := by
  rw [signCentralizer_eq]
  exact blockDiagonal_stable u t

/-- Discriminant relative to the centralizer, before taking the square root of its norm. -/
def centralizerDisc : ℂ :=
  LinearMap.det (1 - (signCentralizer u).mapQ (signCentralizer u) (skewAction t)
    (signCentralizer_stable t u))

theorem centralizerDisc_eq : centralizerDisc t u = mixedDisc u t := by
  have aux (p : Submodule ℂ (splitSkew ι)) (hp : p = blockDiagonal u)
      (hs : p ≤ p.comap (skewAction t)) :
      LinearMap.det (1 - p.mapQ p (skewAction t) hs) = mixedDisc u t := by
    subst p
    exact det_quotientAction u t
  exact aux _ (signCentralizer_eq u) _

theorem deltaIV_centralizerDisc (ht : ∀ i, star (t i) = (t i)⁻¹) :
    EllipticDiscriminant.deltaIV (centralizerDisc t u) = (‖cross u t‖ : ℂ) := by
  rw [centralizerDisc_eq,deltaIV_mixedDisc u t ht]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
