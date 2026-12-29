import Langlands.Endoscopy.Weighted.FacetLeadingModels
import Langlands.Endoscopy.Weighted.FacetMatchedReduction

/-! # Residual instability for toral orbits of greater depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite affineBaseChange splitAffineBaseChange

namespace Leading

/-- Realize the ambient word vectors by the same matrix formulas in both fields. -/
theorem matchedWordMatrices : MatchedWordMatricesStatement.{i,x,y,r,u} := by
  intro D W k _ _ F _ _ _ _ A B P M S w N _ _ hw hs
  obtain ⟨b, m, hb, hv⟩ := hw
  obtain ⟨c, m', hc, hv'⟩ := hs
  obtain ⟨G, hG, q, L, e, he⟩ :=
    SplitWordModel.exists_splitPinning (ULift.{r} (SeparableClosure F)) M.L w b hb
  let : Module.Finite ℤ (characterLattice q.torus) := Module.Finite.equiv L.weight
  have : q.rootDatum.IsReduced := q.isReduced
  obtain ⟨T⟩ := nonempty_simpleRootData q.rootDatum q.base
  let T₁ := dataFor.{u,r} T M.L b hb L e he
  let T₂ := dataFor.{r,u} T S.L c hc L e he
  obtain ⟨ρ, hρ, hU⟩ := local_model M T₁ b m hb hv
  obtain ⟨τ, hτ, hex⟩ := split_model S T₂ c m' hv'
  refine ⟨T.n, ρ, τ, wordMatrix T e, hτ, fun a => ?_, fun Y z => ?_⟩
  · exact (hU a).trans (congrArg (fun Z : Matrix (Fin T.n) (Fin T.n) ℤ =>
      Z.map (Int.castRingHom (SeparableClosure F))) (dataFor_word.{u,r} T M.L b hb L e he a))
  · refine (hex Y z).trans (congrArg₂ (· + ·) ?_ ?_)
    · apply congrArg Matrix.diagonal
      funext j
      apply congrArg Y
      exact (dataFor_weight.{r,u} T S.L c hc L e he j).trans
        ((hρ j).trans (dataFor_weight.{u,r} T M.L b hb L e he j)).symm
    · apply Finset.sum_congr rfl
      intro a _
      exact congrArg (fun Z : Matrix (Fin T.n) (Fin T.n) ℤ =>
        z a • Z.map (Int.castRingHom (AlgebraicClosure k)))
        (dataFor_word.{r,u} T S.L c hc L e he a)

end Leading

/-- The leading term of a lattice vector conjugate to a strictly deeper toral
vector is contracted in the residual group over the algebraic closure. -/
theorem residualLeadingInstability : ResidualLeadingInstabilityStatement.{i,x,y,r,u} :=
  residualLeadingInstability_of_matchedWordMatrices Leading.matchedWordMatrices

end Langlands.Endoscopy.Weighted.Facet
