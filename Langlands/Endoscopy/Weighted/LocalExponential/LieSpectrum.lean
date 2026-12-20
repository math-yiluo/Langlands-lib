import Langlands.GroupScheme.Lie.TranslationJordan
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! # Reduction of geometric Lie eigenvalues to a rational torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.LocalExp

open GroupScheme GroupScheme.Lie Langlands.LinearAlgebra

universe u

variable {K : Type u} [Field K] {E : Type*} [Field E] {n : ℕ}

private theorem root_sub_nilpotent {A B : Matrix (Fin n) (Fin n) E}
    (hn : IsNilpotent (A - B)) (hc : Commute (A - B) B) {z : E}
    (hz : A.charpoly.IsRoot z) : B.charpoly.IsRoot z := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff] at hz ⊢
  intro h
  apply hz
  have hd : Commute (A - B) (algebraMap E _ z - B) :=
    (Algebra.commute_algebraMap_right z (A - B)).sub_right hc
  convert hn.neg.isUnit_add_left_of_commute h hd.neg_left using 1
  abel

variable [PerfectField K] [Algebra K E]

private theorem root_jordan {A B : Matrix (Fin n) (Fin n) K}
    (hb : Matrix.toLin' B = jordanSemisimplePart (Matrix.toLin' A)) {z : E}
    (hz : (A.map (algebraMap K E)).charpoly.IsRoot z) :
    (B.map (algebraMap K E)).charpoly.IsRoot z := by
  obtain ⟨_, hn, _, hc⟩ := jordanSemisimplePart_properties (Matrix.toLin' A)
  unfold jordanNilpotentPart at hn hc
  rw [← hb] at hn hc
  let f : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) E := (algebraMap K E).mapMatrix
  have hn' := (hn.map LinearMap.toMatrixAlgEquiv').map f
  have hc' := (hc.map LinearMap.toMatrixAlgEquiv').map f
  simp only [map_sub,
    show ∀ C : Matrix (Fin n) (Fin n) K, LinearMap.toMatrixAlgEquiv' (Matrix.toLin' C) = C
      from fun C => LinearMap.toMatrixAlgEquiv'_toLinAlgEquiv' C] at hn' hc'
  exact root_sub_nilpotent hn' hc' hz

variable {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

/-- A geometric eigenvalue of the differential comes from a rational tangent vector
in a maximal torus, with the representation restricted to that torus. -/
theorem tangent_root_on_torus (ρ : MatrixRepresentation G (Fin n)) (X : lieKernel G K) {z : E}
    (hz : ((ρ.tangentMatrix K X).map (algebraMap K E)).charpoly.IsRoot z) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j ∧ ∃ Y : lieKernel T.toGrp K,
        (((ρ.restrict j).tangentMatrix K Y).map (algebraMap K E)).charpoly.IsRoot z := by
  have hs := isSemisimpleElement_semisimpleKernel G X
  obtain ⟨T, j, hj, h⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
    1 G [semisimpleKernel G X] rfl (by simpa using hs) (by simp)
  obtain ⟨Y, hY⟩ := h (semisimpleKernel G X) (by simp)
  refine ⟨T, j, hj, Y, ?_⟩
  rw [MatrixRepresentation.tangentMatrix_restrict, hY]
  exact root_jordan (ρ.tangentMatrix_semisimpleKernel X) hz

end Langlands.Endoscopy.Weighted.LocalExp
