import Langlands.Shimura.Unitary.HarrisClozelComplexFactor
import Langlands.Shimura.Unitary.HarrisClozelSignaturePlaceChart
import Langlands.Shimura.Unitary.UnitaryArchimedeanCoefficient

/-! # Evaluating the infinite adelic matrix at a specified embedding -/

noncomputable section

open NumberField Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.Global.RankinSelbergGlobal Langlands.Archimedean
open Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open scoped Classical

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [IsTotallyComplex F] {n : ℕ}
local notation "CP" => {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v}

/-- The complex place underlying an embedding of the totally complex field. -/
def complexPlaceOf (φ : F →+* ℂ) : CP :=
  ⟨InfinitePlace.mk φ, IsTotallyComplex.isComplex _⟩

/-- Whether the given embedding reverses the mixed space coordinate. -/
def complexOrientationOf (φ : F →+* ℂ) : Bool :=
  decide ((InfinitePlace.mk φ).embedding ≠ φ)

theorem complexCoefficientAt_embedding {E : Type} [Field E] (Φ : (E →+* ℝ) → F →+* ℂ)
    (wt : EmbeddingIndex F → Fin n → ℤ) (τ : E →+* ℝ) :
    complexCoefficientAt wt (complexPlaceOf (Φ τ)) (complexOrientationOf (Φ τ)) =
      clozelCoefficientWeight Φ wt τ := by
  have h : ¬ (InfinitePlace.mk (Φ τ)).IsReal :=
    InfinitePlace.not_isReal_iff_isComplex.mpr (complexPlaceOf (Φ τ)).property
  unfold clozelCoefficientWeight embeddingIndexOf
  rw [dite_eq_right h]
  rfl

/-- Evaluation at an embedding, using its induced algebra structure on the target. -/
def complexEvaluation (φ : F →+* ℂ) :
    letI : Algebra F ℂ := φ.toAlgebra
    InfiniteAdeleRing F →ₐ[F] ℂ := by
  let _ : Algebra F ℂ := φ.toAlgebra
  exact (complexCompletionChart φ).val.toAlgHom.comp
    (Pi.evalAlgHom F (fun v : NumberField.InfinitePlace F => v.Completion) (InfinitePlace.mk φ))

private theorem complexEvaluation_mixed (φ : F →+* ℂ) (x : InfiniteAdeleRing F) :
    complexEvaluation φ x =
      if complexOrientationOf φ then
        starRingEnd ℂ ((InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 (complexPlaceOf φ))
      else (InfiniteAdeleRing.ringEquiv_mixedSpace F x).2 (complexPlaceOf φ) := by
  let _ : Algebra F ℂ := φ.toAlgebra
  change (complexCompletionChart φ).val (x (InfinitePlace.mk φ)) = _
  unfold complexOrientationOf
  by_cases h : (InfinitePlace.mk φ).embedding = φ
  · rw [ite_eq_right (by simp [h])]
    unfold complexCompletionChart
    simp only [dite_eq_left h]
    rfl
  · rw [ite_eq_left (decide_eq_true h)]
    unfold complexCompletionChart
    simp only [dite_eq_right h]
    rfl

omit [IsTotallyComplex F] in
private theorem complexPlaceCoordinate_mixed (v w : CP) (c : Bool) (g : ComplexGroup n)
    (i j : Fin n) :
    (InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((complexPlaceCoordinate v c g).val i j)).2 w =
        if w = v then matrixOf (if c then complexConjugation n g else g) i j
        else (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
  let a := complexMatrixChart n (if c then complexConjugation n g else g)
  have ha : complexPlaceCoordinate v c g =
      (archimedeanGLCoordinates F n).symm (complexPlaceGL F n v a) := by cases c <;> rfl
  rw [ha]
  change (InfiniteAdeleRing.ringEquiv_mixedSpace F
    ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm ((complexPlaceGL F n v a).val i j))).2 w = _
  rw [RingEquiv.apply_symm_apply]
  change ((Pi.mulSingle v a : CP → (Matrix (Fin n) (Fin n) ℂ)ˣ) w).val i j = _
  by_cases h : w = v
  · subst w
    rw [Pi.mulSingle_eq_same, ite_eq_left rfl]
    rfl
  · rw [Pi.mulSingle_eq_of_ne h, ite_eq_right h]
    rfl

/-- At the specified embedding the two changes of orientation cancel. -/
theorem complexEvaluation_coordinate (φ : F →+* ℂ) (g : ComplexGroup n) :
    (complexPlaceCoordinate (complexPlaceOf φ) (complexOrientationOf φ) g).val.map
      (complexEvaluation φ) = matrixOf g := by
  ext i j
  rw [Matrix.map_apply, complexEvaluation_mixed, complexPlaceCoordinate_mixed, ite_eq_left rfl]
  cases complexOrientationOf φ <;> simp [matrixOf_complexConjugation]

/-- At a different place the same adelic matrix evaluates to the identity. -/
theorem complexEvaluation_coordinate_ne (φ : F →+* ℂ) (v : CP) (h : complexPlaceOf φ ≠ v)
    (c : Bool) (g : ComplexGroup n) :
    (complexPlaceCoordinate v c g).val.map (complexEvaluation φ) = 1 := by
  ext i j
  rw [Matrix.map_apply, complexEvaluation_mixed, complexPlaceCoordinate_mixed, ite_eq_right h]
  by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

end Langlands.Shimura.HarrisClozel
