import Langlands.Ngo.LieRegularCodimension
import Langlands.Ngo.ChevalleyDominance
import Langlands.Algebra.GradedSl2Kernel

/-! # Openness, invariance and codimension for the regular Lie locus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped Langlands.GroupScheme.Lie.FieldLie
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

private theorem nonzero_triple {L : Type u} [Field L] {a : Fin 3 → L} (ha : a ≠ 0) :
    a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
  by_contra! h
  apply ha
  funext i
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

set_option maxRecDepth 3000 in
theorem lieRegularStatement : LieRegularStatement.{u} := by
  intro k _ G _ p hc b hb
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : FiniteDimensional k (Additive (lieKernel G k)) := Lie.finiteDimensional_lieKernel G
  have hlb := rank_le_stabilizerDimension_of_dominance p b hb (Chevalley.dominance p hc)
  have ho := isOpen_lieRegularSet_of_rank_le p b hlb
  refine ⟨ho, invariant_lieRegular_of_isOpen p b ho,
    three_le_stalk_of_regular_family p b hb ho
      ![principalPlus p, principalH p, principalMinus p] ?_⟩
  intro L _ _ a ha
  rw [Fin.sum_univ_three]
  apply mem_lieRegular_of_ker_ad p b hb hlb
  have h := (principalGrading k G p hc).2.2.1
  have hK := h.finrank_ker_baseChange_le L hc.sl2_bound (a 0) (a 1) (a 2) (nonzero_triple ha)
  rw [finrank_principalGrade_zero] at hK
  exact (finrank_ker_ad_principal_combination p hc (a 0) (a 1) (a 2)).trans hK

end Langlands.Ngo
