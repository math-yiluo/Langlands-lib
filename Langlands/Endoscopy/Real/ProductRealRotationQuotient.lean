import Langlands.Endoscopy.Real.ProductRealRotationMixedDet

/-! # The mixed discriminant on the orthogonal Lie algebra quotient -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock

variable {ι : Type*}

/-- Exchange the two isotropic axes of a plane. -/
def oppositeAxis (i : ι × Bool) : ι × Bool := (i.1, !i.2)

@[simp] theorem oppositeAxis_twice (i : ι × Bool) : oppositeAxis (oppositeAxis i) = i := by
  simp [oppositeAxis]

/-- Skew endomorphisms for the split symmetric form pairing opposite axes. -/
def splitSkew (ι : Type*) : Submodule ℂ (Matrix (ι × Bool) (ι × Bool) ℂ) where
  carrier := {X | ∀ i j, X i j = - X (oppositeAxis j) (oppositeAxis i)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j
    rw [Matrix.add_apply,Matrix.add_apply,hX i j,hY i j,neg_add]
  smul_mem' := by
    intro c X hX i j
    rw [Matrix.smul_apply,Matrix.smul_apply,hX i j,smul_neg]

variable (u : ι → ℤˣ) (t : ι → ℂˣ)

/-- Read the entries of the map from the negative to the positive block. -/
def rectangle : splitSkew ι →ₗ[ℂ] (Entry u → ℂ) where
  toFun X e := X.val (e.1.1.val,e.1.2) (e.2.1.val,e.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def rectanglePart (Y : Entry u → ℂ) (i j : ι × Bool) : ℂ :=
  if hi : u i.1 = 1 then
    if hj : u j.1 ≠ 1 then Y ((⟨i.1,hi⟩,i.2),(⟨j.1,hj⟩,j.2)) else 0
  else 0

theorem rectangle_surjective : Function.Surjective (rectangle u) := by
  intro Y
  let f := rectanglePart u Y
  let X := Matrix.of (fun i j => f i j - f (oppositeAxis j) (oppositeAxis i))
  have hX : X ∈ splitSkew ι := by
    intro i j
    simp only [X,Matrix.of_apply,oppositeAxis_twice,neg_sub]
  refine ⟨⟨X,hX⟩,?_⟩
  funext ⟨⟨i,a⟩,⟨j,b⟩⟩
  change X (i.val,a) (j.val,b) = Y ((i,a),(j,b))
  simp [X,f,rectanglePart,oppositeAxis,i.property,j.property]

/-- Block diagonal skew endomorphisms. -/
def blockDiagonal : Submodule ℂ (splitSkew ι) := LinearMap.ker (rectangle u)

theorem mem_blockDiagonal_iff (X : splitSkew ι) :
    X ∈ blockDiagonal u ↔ ∀ i j : ι × Bool, u i.1 ≠ u j.1 → X.val i j = 0 := by
  change rectangle u X = 0 ↔ _
  constructor
  · intro h i j hij
    by_cases hi : u i.1 = 1
    · have hj : u j.1 ≠ 1 := fun hj => hij (hi.trans hj.symm)
      exact congrFun h ((⟨i.1,hi⟩,i.2),(⟨j.1,hj⟩,j.2))
    · have hj : u j.1 = 1 := by
        by_contra hn
        exact hij ((Int.units_ne_iff_eq_neg.mp hi).trans (Int.units_ne_iff_eq_neg.mp hn).symm)
      rw [X.property i j,neg_eq_zero]
      exact congrFun h ((⟨j.1,hj⟩,!j.2),(⟨i.1,hi⟩,!i.2))
  · intro h
    funext e
    exact h (e.1.1.val,e.1.2) (e.2.1.val,e.2.2) (fun he => e.2.1.property (he.symm.trans e.1.1.property))

/-- Restriction identifies the quotient with a single rectangular block. -/
def rectangleEquiv : (splitSkew ι ⧸ blockDiagonal u) ≃ₗ[ℂ] (Entry u → ℂ) :=
  (rectangle u).quotKerEquivOfSurjective (rectangle_surjective u)

theorem rectangleEquiv_mk (X : splitSkew ι) :
    rectangleEquiv u ((blockDiagonal u).mkQ X) = rectangle u X := rfl

private theorem axisValue_opposite (i : ι × Bool) :
    axisValue (t (oppositeAxis i).1) (oppositeAxis i).2 = (axisValue (t i.1) i.2)⁻¹ := by
  cases i with | mk i b => cases b <;> simp [oppositeAxis,axisValue]

/-- Conjugation by the torus in isotropic coordinates. -/
def skewAction : Module.End ℂ (splitSkew ι) where
  toFun X := ⟨Matrix.of (fun i j => (axisValue (t i.1) i.2 / axisValue (t j.1) j.2).val * X.val i j), by
    intro i j
    simp only [Matrix.of_apply,axisValue_opposite,inv_div_inv,X.property i j,mul_neg]⟩
  map_add' X Y := by
    apply Subtype.ext
    ext i j
    simp [mul_add]
  map_smul' c X := by
    apply Subtype.ext
    ext i j
    simp [mul_left_comm]

theorem skewAction_matrix [Fintype ι] (X : splitSkew ι) :
    (skewAction t X).val =
      Matrix.diagonal (fun i : ι × Bool => (axisValue (t i.1) i.2).val) * X.val *
      Matrix.diagonal (fun j : ι × Bool => ((axisValue (t j.1) j.2)⁻¹).val) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [skewAction,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    div_eq_mul_inv,Units.val_mul,mul_right_comm]

theorem rectangle_action (X : splitSkew ι) :
    rectangle u (skewAction t X) = mixedAction u t (rectangle u X) := rfl

theorem blockDiagonal_stable : blockDiagonal u ≤ (blockDiagonal u).comap (skewAction t) := by
  intro X hX
  change rectangle u (skewAction t X) = 0
  change rectangle u X = 0 at hX
  rw [rectangle_action,hX,map_zero]

def quotientAction : Module.End ℂ (splitSkew ι ⧸ blockDiagonal u) :=
  (blockDiagonal u).mapQ (blockDiagonal u) (skewAction t) (blockDiagonal_stable u t)

theorem rectangleEquiv_action (x : splitSkew ι ⧸ blockDiagonal u) :
    rectangleEquiv u (quotientAction u t x) = mixedAction u t (rectangleEquiv u x) := by
  obtain ⟨X,rfl⟩ := (blockDiagonal u).mkQ_surjective x
  exact rectangle_action u t X

theorem det_quotientAction [Fintype ι] :
    LinearMap.det (1 - quotientAction u t) = mixedDisc u t := by
  let e := rectangleEquiv u
  have he : e.toLinearMap ∘ₗ (1 - quotientAction u t) ∘ₗ e.symm.toLinearMap =
      1 - mixedAction u t := by
    apply LinearMap.ext
    intro x
    change e (e.symm x - quotientAction u t (e.symm x)) = x - mixedAction u t x
    rw [map_sub,show e (quotientAction u t (e.symm x)) = _ from rectangleEquiv_action u t _,
      e.apply_symm_apply]
  rw [mixedDisc,← he,LinearMap.det_conj]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.SignBlock
