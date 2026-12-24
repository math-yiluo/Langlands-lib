import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter
import Langlands.Endoscopy.Weighted.GradeBracketLift
import Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity
import Langlands.Endoscopy.Weighted.AmbientBracketDuality
import Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter
import Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof
import Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof
import Langlands.Endoscopy.Weighted.AssociatedCocharacterDataProof

/-!
# Proof of the graded associated cocharacter statement

`gradedAssociatedCocharacter_of_centralizer_ambient` derives
`GradedAssociatedCocharacterStatement` from `FixedNegativeCentralizerCocharacterStatement` and
`AmbientBracketSurjectivityStatement` by `grade_bracket_lift`. `gradedAssociatedCocharacter`
applies it to the theorems `adjointExpansionReduction`, `adjointUnipotentExpansionStatement`,
`associatedCocharacterData` and `ambientBracketSurjectivity`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- A cocharacter of the connected fixed group for which `X` has weight `2` and whose negative
weight spaces meet the centralizer of `X` trivially, together with positive-weight bracket
surjectivity in the ambient Lie algebra, gives the graded associated cocharacter. -/
theorem gradedAssociatedCocharacter_of_centralizer_ambient
    (hcent : FixedNegativeCentralizerCocharacterStatement.{u})
    (hamb : AmbientBracketSurjectivityStatement.{u}) :
    GradedAssociatedCocharacterStatement.{u} := by
  intro k _ _ G _ hG N hN hrk m _ hm a C _ _ j hj hcl r X hX hnil
  have : Smooth G.X.hom := IsConnectedReductive.smooth hG
  obtain ⟨χ, hx, hc⟩ := hcent k G hG N hN hrk m hm a C j hj hcl r X hX hnil
  exact ⟨χ, hx, fun i hi y hy => grade_bracket_lift a j hj r χ i hX hx hy
    (hamb k G hG N hN hrk _ X hx hc i hi y hy.2)⟩

/-- **Graded associated cocharacter** (Waldspurger, *Endoscopie et changement de
caractéristique*, Lemme 2.9.1, proof of Lemme 2.9.2 and proof of Lemme 2.10.2): a nilpotent `X`
in a grade of a tame grading of a connected reductive group over a finite field of good
characteristic has a cocharacter of the connected fixed group for which `X` has weight `2` and
`ad X` maps each positive weight `i` of `Lie(G₀)` onto the weight `i + 2` of the grade of `X`. -/
theorem gradedAssociatedCocharacter : GradedAssociatedCocharacterStatement.{u} :=
  gradedAssociatedCocharacter_of_centralizer_ambient
    (adjointExpansionReduction adjointUnipotentExpansionStatement associatedCocharacterData
      ambientBracketSurjectivity)
    ambientBracketSurjectivity

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
