import Langlands.BaseChange.Unitary.SimilitudeRingTransport
import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.Shimura.Unitary.FiniteModels

/-! # Topological comparison with the maximal-Witt matrix model -/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.Shimura.FiniteUnitary

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S T N : Type*} [CommRing S] [CommRing T] [CommRing N] [Algebra T N]
  [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace N] {n : ℕ}
  (C : SimilitudeModel S n)

omit [TopologicalSpace T] [TopologicalSpace N] in
/-- The antidiagonal adjoint in the entries of a maximal-Witt matrix. -/
theorem maxWittAdjoint_entry (c : AlgebraInvolution T N)
    (X : Matrix (Fin n) (Fin n) N) (i j : Fin n) :
    maxWittAdjoint c n X i j = c (X j.rev i.rev) := by
  classical
  rw [maxWittAdjoint_formula, Matrix.mul_apply]
  have hleft (k : Fin n) :
      (maxWittGram N n * matrixTranspose c n X) i k = c (X k i.rev) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [maxWittGram]
    · intro l _ hl
      simp [maxWittGram, Ne.symm hl]
    · simp
  simp_rw [hleft]
  rw [Finset.sum_eq_single j.rev]
  · simp [maxWittGram]
  · intro k _ hk
    have hrev : k.rev ≠ j := fun h => hk (by simpa using congrArg Fin.rev h)
    simp [maxWittGram, hrev]
  · simp

/-- Convert the product of matrix rings into matrices over the transported coefficient algebra. -/
def maxWittMatrixCoordinates (e : C.M ≃+* N) :
    C.unitary.R ≃+* Matrix (Fin n) (Fin n) N :=
  C.unitary.matrixCoordinates.symm.trans e.mapMatrix

omit [TopologicalSpace N] in
@[simp] theorem maxWittMatrixCoordinates_apply (e : C.M ≃+* N)
    (A : C.unitary.R) (i j : Fin n) :
    C.maxWittMatrixCoordinates e A i j = e (fun w => A w i j) := rfl

omit [TopologicalSpace T] [TopologicalSpace N] in
/-- A coefficient equivalence respecting conjugation identifies the two adjoints. -/
theorem maxWittMatrixCoordinates_adjoint (c : AlgebraInvolution T N)
    (e : C.M ≃+* N) (he : ∀ a, e (C.unitary.coefficientConjugation a) = c (e a))
    (A : C.unitary.R) :
    C.maxWittMatrixCoordinates e (C.adjoint A) =
      maxWittAdjoint c n (C.maxWittMatrixCoordinates e A) := by
  ext i j
  simp only [maxWittAdjoint_entry, C.maxWittMatrixCoordinates_apply, C.adjoint_entry]
  exact he (fun w => A w j.rev i.rev)

omit [TopologicalSpace T] [TopologicalSpace N] in
/-- A scalar-compatible coefficient equivalence sends scalar matrices to scalar matrices. -/
theorem maxWittMatrixCoordinates_scalar (s : S ≃+* T) (e : C.M ≃+* N)
    (hs : ∀ a, e (C.scalar a) = algebraMap T N (s a)) (a : S) :
    C.maxWittMatrixCoordinates e (algebraMap S C.unitary.R a) =
      algebraMap T (Matrix (Fin n) (Fin n) N) (s a) := by
  classical
  ext i j
  change C.maxWittMatrixCoordinates e (C.scalarMatrix a) i j = _
  simp only [C.maxWittMatrixCoordinates_apply, C.scalarMatrix_apply,
    Matrix.algebraMap_matrix_apply]
  by_cases h : i = j
  · simp [h, hs]
  · simp only [h, ite_false]
    change e (0 : C.M) = 0
    rw [map_zero]

/-- The entrywise matrix coordinates and their inverse are continuous. -/
theorem continuous_maxWittMatrixCoordinates (e : C.M ≃+* N) (he : Continuous e) :
    Continuous (C.maxWittMatrixCoordinates e) := by
  have hm : Continuous (e.mapMatrix : Matrix (Fin n) (Fin n) C.M ≃+* Matrix (Fin n) (Fin n) N) :=
    continuous_pi fun i => continuous_pi fun j =>
      show Continuous (fun (A : Matrix (Fin n) (Fin n) C.M) => e (A i j)) from
        he.comp ((continuous_apply j).comp (continuous_apply i))
  exact hm.comp C.unitary.matrixCoordinatesHomeomorph.symm.continuous

/-- Continuity of the inverse matrix coordinates follows entrywise as well. -/
theorem continuous_maxWittMatrixCoordinates_symm (e : C.M ≃+* N) (he : Continuous e.symm) :
    Continuous (C.maxWittMatrixCoordinates e).symm := by
  have hm : Continuous
      (e.symm.mapMatrix : Matrix (Fin n) (Fin n) N ≃+* Matrix (Fin n) (Fin n) C.M) :=
    continuous_pi fun i => continuous_pi fun j =>
      show Continuous (fun (A : Matrix (Fin n) (Fin n) N) => e.symm (A i j)) from
        he.comp ((continuous_apply j).comp (continuous_apply i))
  exact C.unitary.matrixCoordinatesHomeomorph.continuous.comp hm

/-- A conjugation-compatible homeomorphism of coefficients gives the maximal-Witt
comparison on actual similitude groups. -/
def maxWittSimilitudesHomeomorph (c : AlgebraInvolution T N) (s : S ≃+* T) (e : C.M ≃+* N)
    (he : ∀ a, e (C.unitary.coefficientConjugation a) = c (e a))
    (hs : ∀ a, e (C.scalar a) = algebraMap T N (s a))
    (heF : Continuous e) (heB : Continuous e.symm)
    (hsF : Continuous s) (hsB : Continuous s.symm) :
    C.G ≃ₜ* (maxWittAdjoint c n).similitudes :=
  C.adjoint.similitudesHomeomorphOfRingEquivs (maxWittAdjoint c n)
    (C.maxWittMatrixCoordinates e) s (C.maxWittMatrixCoordinates_adjoint c e he)
    (C.maxWittMatrixCoordinates_scalar s e hs)
    (C.continuous_maxWittMatrixCoordinates e heF) (C.continuous_maxWittMatrixCoordinates_symm e heB)
    hsF hsB

@[simp] theorem maxWittSimilitudesHomeomorph_multiplier
    (c : AlgebraInvolution T N) (s : S ≃+* T) (e : C.M ≃+* N)
    (he : ∀ a, e (C.unitary.coefficientConjugation a) = c (e a))
    (hs : ∀ a, e (C.scalar a) = algebraMap T N (s a))
    (heF : Continuous e) (heB : Continuous e.symm)
    (hsF : Continuous s) (hsB : Continuous s.symm) (g : C.G) :
    (maxWittAdjoint c n).multiplier (C.maxWittSimilitudesHomeomorph c s e he hs heF heB hsF hsB g) =
      Units.map s.toMonoidHom (C.multiplier g) := rfl

end Langlands.BaseChange.Unitary.SimilitudeModel
