import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLConjugation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealUnitaryAssembly
import Langlands.Endoscopy.GenericIntertwining.ComplexClassicalImaginary

/-! # Complex Weil matrices attached to changes of Hilbert GL blocks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open Langlands.Weil.Archimedean Langlands.RealReductive ArchimedeanGLFactor
open Langlands.LocalFactor.Archimedean (ComplexCharacterData complexConjugation)
open Langlands.Archimedean (complexCharacterDataInv)
open scoped _root_.Matrix

universe w
variable {n : ℕ} {π : HilbertRepresentation.{0,w} (GL (Fin n) ℂ)} {χ χ' : TorusCharacter n}

/-- Apply the normalized imaginary power of the complex norm to every entry. -/
def shiftCharacters (χ : TorusCharacter n) (t : ℝ) : TorusCharacter n :=
  χ * fun _ => (imaginaryData t).character

/-- The reverse order comes from inverse transpose on upper triangular induction. -/
def inverseCharacters (χ : TorusCharacter n) : TorusCharacter n :=
  fun i => (χ i.rev)⁻¹

/-- Field conjugation on Weil group arguments. -/
def conjugateCharacters (χ : TorusCharacter n) : TorusCharacter n :=
  fun i => (χ i).comp complexConjugation

private theorem get_map {α β : Type} (f : α → β) (ds : List α)
    (hr : ds.length = n) (he : (ds.map f).length = n) (i : Fin n) :
    (ds.map f).get (Fin.cast he.symm i) = f (ds.get (Fin.cast hr.symm i)) := by
  simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map]

private theorem get_reverse_map {α β : Type} (f : α → β) (ds : List α)
    (hr : ds.length = n) (he : (ds.reverse.map f).length = n) (i : Fin n) :
    (ds.reverse.map f).get (Fin.cast he.symm i) = f (ds.get (Fin.cast hr.symm i.rev)) := by
  simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_map, List.getElem_reverse,
    Fin.val_rev]
  congr 2
  omega

theorem IsGLCharacterParameter.shift (h : IsGLCharacterParameter π χ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (t : ℝ) :
    IsGLCharacterParameter ((complexTwist n (t * Complex.I) (by simp)).change π)
      (shiftCharacters χ t) := by
  obtain ⟨ds, hr, hd, hb, rfl⟩ := h
  let f := fun d : ComplexCharacterData => d.mul (imaginaryData t)
  have he : (ds.map f).length = n := by rw [List.length_map, hr]
  refine ⟨ds.map f, he, hd.twist hu hi (t * Complex.I) (by simp),
    hb.twist (t * Complex.I) (by simp), ?_⟩
  funext i
  exact congrArg ComplexCharacterData.character (get_map f ds hr he i).symm

theorem IsGLCharacterParameter.transpose (h : IsGLCharacterParameter π χ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsGLCharacterParameter ((complexTranspose n).change π) (inverseCharacters χ) := by
  obtain ⟨ds, hr, hd, hb, rfl⟩ := h
  have he : (ds.reverse.map complexCharacterDataInv).length = n := by
    rw [List.length_map, List.length_reverse, hr]
  refine ⟨_, he, hd.transpose hu hi, hb.transpose, ?_⟩
  funext i
  exact congrArg ComplexCharacterData.character
    (get_reverse_map complexCharacterDataInv ds hr he i).symm

theorem IsGLCharacterParameter.conjugate (h : IsGLCharacterParameter π χ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsGLCharacterParameter ((fieldConjugation n).change π) (conjugateCharacters χ) := by
  obtain ⟨ds, hr, hd, hb, rfl⟩ := h
  have he : (ds.map ComplexCharacterData.conj).length = n := by rw [List.length_map, hr]
  refine ⟨_, he, hd.conjugate hu hi, hb.conjugate, ?_⟩
  funext i
  exact congrArg ComplexCharacterData.character
    (get_map ComplexCharacterData.conj ds hr he i).symm

theorem IsGLCharacterParameter.conjugateTranspose (h : IsGLCharacterParameter π χ)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) :
    IsGLCharacterParameter ((complexTranspose n).change ((fieldConjugation n).change π))
      (inverseCharacters (conjugateCharacters χ)) :=
  (h.conjugate hu hi).transpose ((fieldConjugation n).unitary π hu)
    ((fieldConjugation n).irreducible π hi)

theorem glParameter_shiftCharacters (χ : TorusCharacter n) (t : ℝ) (z : ComplexWeil) :
    (glParameter (shiftCharacters χ t) z).val =
      ((((complexNorm z : ℝˣ) : ℝ) : ℂ) ^ ((t : ℂ) * Complex.I)) •
        (glParameter χ z).val := by
  rw [coe_glParameter, coe_glParameter]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [shiftCharacters, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.mul_apply,
      ContinuousMonoidHom.mul_apply, Units.val_mul, imaginaryData_apply, smul_eq_mul]
    rw [mul_comm]
  · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hij]

theorem glParameter_conjugateCharacters (χ : TorusCharacter n) (z : ComplexWeil) :
    glParameter (conjugateCharacters χ) z = glParameter χ (star z) := rfl

theorem glParameter_inverseCharacters (χ : TorusCharacter n) :
    ∃ a : GL (Fin n) ℂ, ∀ z, glParameter (inverseCharacters χ) z =
      a * (glParameter χ z)⁻¹ * a⁻¹ := by
  obtain ⟨a, ha⟩ := glParameter_conjugate_of_reorder
    (χ := χ⁻¹) (χ' := inverseCharacters χ) Fin.revPerm (fun _ => rfl)
  refine ⟨a, fun z => ?_⟩
  have hi : glParameter χ⁻¹ z = (glParameter χ z)⁻¹ := by
    rw [← map_inv]
    apply Units.ext
    rw [coe_glParameter, coe_glParameter]
    congr 1
    funext i
    simp
    exact Units.val_inv_eq_inv_val (χ i z)
  rw [ha, hi]

theorem glParameter_conjugateTranspose (χ : TorusCharacter n) :
    ∃ a : GL (Fin n) ℂ, ∀ z, glParameter (inverseCharacters (conjugateCharacters χ)) z =
      a * (glParameter χ (star z))⁻¹ * a⁻¹ :=
  glParameter_inverseCharacters (conjugateCharacters χ)

theorem IsGLCharacterParameter.unique_up_to_conjugacy (h : IsGLCharacterParameter π χ)
    (h' : IsGLCharacterParameter π χ') :
    ∃ a : GL (Fin n) ℂ, ∀ z, glParameter χ' z = a * glParameter χ z * a⁻¹ := by
  obtain ⟨e, he⟩ := h.reorder h'
  exact glParameter_conjugate_of_reorder e he

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
