import Langlands.Covering.KazhdanPatterson.KPReversedProductStatement
import Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal

/-! # Induction from the reversed shape and from the opposite parabolic -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 5.2(3), second isomorphism: normalized induction of `A'`
along the standard parabolic of the reversed shape is isomorphic to normalized induction of
`A ≅ x ↦ A'(g⁻¹ x g)` along the parabolic opposite to the standard parabolic of `B`. -/
theorem kpOppositeInductionReversal : KPOppositeInductionReversalStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B g hg hgM A A' eA
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨eA⟩ := eA
  let R := kpParabolicTriple σ D hn B.reverse
  let T := kpOppositeParabolicTriple σ D hn B
  have hgU : ∀ x : σ.Extension, x ∈ T.U ↔ g⁻¹ * x * g ∈ R.U := by
    intro x
    have h := kpRadical_reversal_conjugation σ D hn B g hg (g⁻¹ * x * g)
    have e : g⁻¹⁻¹ * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [e] at h
    exact h.symm
  have hδR := isUnimodularModulus_of_isLimitOfCompactSubgroups R.U R.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B.reverse)
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ D hn B g hg)
  let eUpper := (ClosedSemidirect.trivialRadicalCharacter R).normalizedInductionIso
    R.isSemidirectDecomposition rfl hδR A'.obj
  let eConj := inductionConjugationIsoApp R.isSemidirectDecomposition T.isSemidirectDecomposition
    g (kpReverse_conj_mem_oppositeParabolic_iff σ D hn B g hg) hgM hgU R.closed_U T.closed_U
    A'.obj
  let I := normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition T.closed_U
  let eLower := (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso
    T.isSemidirectDecomposition rfl hδT A.obj
  exact ⟨ObjectProperty.isoMk _ (eUpper ≪≫ eConj ≪≫ I.mapIso eA.symm ≪≫ eLower.symm)⟩

end Langlands.KazhdanPatterson
