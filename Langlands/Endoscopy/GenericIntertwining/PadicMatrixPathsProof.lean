import Langlands.Endoscopy.GenericIntertwining.PadicMatrixPaths
import Langlands.Endoscopy.GenericIntertwining.ClassicalMatrixParameterProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPathProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalFoldProof

/-! # Restricting the positive weight model to a signed path -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight LiftScalar MatrixWeight OppositeRoot ClassicalMatrix
open WeilDeligneRepresentation.LinearAlgebra
open scoped Classical Pointwise

universe u v

/-- The two identity maps through the opposite chamber make all weights return. -/
private theorem positive_index {k : Kind} {n : ℕ} (L : Levi k n) (hL : L.Standard) :
    ∃ Q : Path (Weight n), Q.returning = positiveWeights L := by
  have hd := ClassicalWeight.disjoint hL
  let T := positiveWeights L
  let Q : Path (Weight n) :=
    ⟨T, -T, T, hd, by simpa only [neg_neg] using hd.symm, hd,
      AddMonoidHom.id _, AddMonoidHom.id _,
      fun _ h => by simpa only [AddMonoidHom.id_apply, neg_neg, Finset.union_comm] using h,
      fun _ h => by simpa only [AddMonoidHom.id_apply, neg_neg, Finset.union_comm] using h⟩
  refine ⟨Q, ?_⟩
  ext β
  simp [Path.returning, Q, T]

theorem padicMatrixPaths : PadicMatrixPathsStatement.{u,v} := by
  intro k n L hL
  refine ⟨positive_index L hL, ?_⟩
  intro Q hQ p _ F E ψ m w S hS φ hφ ρ ξ τ Y
  obtain ⟨hs, J, hp, hd, he, ht⟩ :=
    classicalMatrixParameter.1 L hL Q w S hS φ hφ ρ ξ τ Y
  refine ⟨hs, ?_, ?_⟩
  · exact hp ▸ J.cont
  intro M N hM hN a b ha hb
  obtain ⟨P, x, c, hP⟩ := classicalWeightPath k n L M N hL hM hN a b ha hb
  obtain ⟨A, R, hR⟩ := classicalFold k n L M N hL hM hN a b ha hb
  have sub : P.returning ⊆ Q.returning := by
    rw [hQ, ← hP.first]
    exact fun _ h => (Finset.mem_filter.mp h).2.1
  let Mo : Model L P w S.sign ρ ξ τ :=
    ⟨Y.adjoint, Y.diagram, fun β h => Y.pinned β (sub h), Y.read, Y.injective,
      fun β h => Y.basis β (sub h), Y.U, Y.triangular, Y.diagonal, Y.conjugation⟩
  let J' : PadicClassical.Parameter.{u,v} ψ w L P :=
    ⟨J.splitting, J.split, J.pair, J.cont, fun β h => J.opposite β (sub h),
      J.torus, J.pinned, J.continuous, fun β h => J.basis β (sub h), fun β h => J.levi β (sub h)⟩
  exact ⟨P, x, c, A, R, Mo, J', hP, hR, rfl, rfl, rfl, hp, hd, he, ht⟩

end Langlands.Endoscopy.GenericIntertwining
