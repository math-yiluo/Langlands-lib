import Langlands.Endoscopy.Parameter.ConjugateDuality
import Mathlib.Tactic.Ring

/-!
# Parity on a line and on the standard plane
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter

open Matrix LinearMap.BilinForm

universe u

/-- A character on a complex line as a matrix representation. -/
def lineRepresentation {Γ : Type u} [Group Γ] (χ : Γ →* ℂˣ) : Γ →* GL (Fin 1) ℂ :=
  (GeneralLinearGroup.scalar (Fin 1)).comp χ

private lemma line_unitary {Γ : Type u} [Group Γ] (D : ConjugationData Γ) (χ : Γ →* ℂˣ)
    (hc : ∀ g, χ (D.c g) = (χ g)⁻¹) (hd : χ D.d = 1) :
    ForUnitary D 1 (lineRepresentation χ) := by
  refine ⟨Or.inl (by simp), (1 : Matrix (Fin 1) (Fin 1) ℂ).toBilin', ⟨?_, ?_⟩, ?_⟩
  · exact nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)
  · intro g x y
    simp [lineRepresentation, toBilin'_apply, hc, Matrix.scalar_apply]
  · intro x y
    simp [lineRepresentation, hd, toBilin'_apply, mul_comm]

/-- Inversion with nonidentity lift square on the multiplicative group. -/
def inversionData : ConjugationData ℂˣ where
  c := MulEquiv.inv ℂˣ
  d := -1
  fixed := by simp
  twice x := by simp [mul_comm]

example : ForUnitary inversionData 1 (lineRepresentation ((MonoidHom.id ℂˣ) ^ 2)) := by
  apply line_unitary
  · intro g
    simp [inversionData]
  · simp [inversionData]

/-- The determinant pairing on the standard complex plane. -/
def planeAlternatingForm : LinearMap.BilinForm ℂ (Fin 2 → ℂ) :=
  (!![(0 : ℂ), 1; -1, 0]).toBilin'

private lemma plane_apply (x y : Fin 2 → ℂ) :
    planeAlternatingForm x y = x 0 * y 1 - x 1 * y 0 := by
  simp [planeAlternatingForm, toBilin'_apply, Fin.sum_univ_two, sub_eq_add_neg]

private lemma plane_nondegenerate : planeAlternatingForm.Nondegenerate := by
  exact nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp [det_fin_two])

example : ForOddSO 1 (SpecialLinearGroup.toGL :
    SpecialLinearGroup (Fin 2) ℂ →* GL (Fin 2) ℂ) := by
  refine ⟨⟨Or.inr rfl, planeAlternatingForm, ⟨plane_nondegenerate, ?_⟩, ?_⟩, ?_⟩
  · intro g x y
    change planeAlternatingForm (g.val *ᵥ x) (g.val *ᵥ y) = planeAlternatingForm x y
    calc
      _ = g.val.det * planeAlternatingForm x y := by
        simp only [plane_apply, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
        ring
      _ = _ := by rw [g.prop, one_mul]
  · intro x y
    simp [ConjugationData.untwisted, plane_apply]
    ring
  · ext g : 1
    exact SpecialLinearGroup.coeToGL_det g

example {Γ : Type u} [Group Γ] :
    HasParity (.untwisted Γ) (1 : Γ →* GL (Fin 2) ℂ) 1 ∧
    HasParity (.untwisted Γ) (1 : Γ →* GL (Fin 2) ℂ) (-1) := by
  refine ⟨⟨Or.inl rfl, (1 : Matrix (Fin 2) (Fin 2) ℂ).toBilin', ⟨?_, ?_⟩, ?_⟩,
    ⟨Or.inr rfl, planeAlternatingForm, ⟨plane_nondegenerate, ?_⟩, ?_⟩⟩
  · exact nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)
  · simp
  · simp [toBilin'_apply', dotProduct_comm]
  · simp
  · intro x y
    simp [plane_apply]
    ring

end Langlands.Endoscopy.Parameter
