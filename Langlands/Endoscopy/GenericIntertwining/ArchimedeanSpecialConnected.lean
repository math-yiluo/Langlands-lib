import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialConnectedStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.LinearAlgebra.ComplexOrthogonalMatrices

/-! # Passing from the determinant-one matrix locus to the orthogonal subgroup -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.QuadraticForm _root_.Topology
open SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

private theorem range_special {n : ℕ} (J : GeneralLinear n ℂ) :
    Set.range (fun x : special J => x.val.val) = properMatrices J.val := by
  ext A
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(mem_isometries J _).mp x.property.1,
      congrArg Units.val (MonoidHom.mem_ker.mp x.property.2)⟩
  · rintro ⟨hA, hd⟩
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A (ne_of_eq_of_ne hd one_ne_zero)
    exact ⟨⟨g, (mem_isometries J _).mpr hA, MonoidHom.mem_ker.mpr (Units.ext hd)⟩, rfl⟩

theorem specialConnected : SpecialConnectedStatement := by
  intro n J hs
  have he : IsEmbedding (fun x : special J => x.val.val) :=
    Units.isOpenEmbedding_val.isEmbedding.comp IsEmbedding.subtypeVal
  apply he.toHomeomorph.connectedSpace_iff.mpr
  rw [← isConnected_iff_connectedSpace, range_special,
    ← component_matrixIsometries _ hs (GeneralLinear.determinant J).ne_zero]
  exact isConnected_connectedComponentIn_iff.mpr (one_mem_matrixIsometries _)

/-- The split even forms include the plane, with no rank restriction. -/
theorem evenSO_connectedSpace (m : ℕ) : ConnectedSpace (evenSO m true ℂ) := by
  apply specialConnected _ (evenGram m true ℂ)
  ext i j
  simp only [Matrix.transpose_apply, evenGram, ↓reduceIte, monomial_apply, Fin.revPerm_apply]
  have he : j = i.rev ↔ i = j.rev := ⟨fun h => by rw [h, Fin.rev_rev],
    fun h => by rw [h, Fin.rev_rev]⟩
  simp only [he, Pi.one_apply]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
