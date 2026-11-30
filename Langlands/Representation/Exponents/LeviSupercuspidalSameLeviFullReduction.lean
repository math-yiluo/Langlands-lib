import Langlands.Representation.Exponents.LeviSupercuspidalSameLeviReduction
import Langlands.Representation.Exponents.LeviSameLeviEmbeddingReduction
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingStatement

/-! # The full same-Levi corollary from association and cuspidal embedding -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The exact corollary follows from association at the two needed carrier
universes and the unrestricted represented cuspidal embedding theorem. -/
def LeviSupercuspidalSameLeviFullReductionStatement : Prop :=
  LeviSupercuspidalInductionAssociationStatement.{u, v} →
  LeviSupercuspidalInductionAssociationStatement.{u, max u v} →
  LeviCuspidalEmbeddingStatement.{u, max u v} →
  LeviSupercuspidalInductionSameLeviStatement.{u, v}

/-- Conditional deduction of every part of Renard VI.5.4 Corollary.
The association and embedding theorems remain explicit prerequisites. -/
theorem leviSupercuspidalSameLevi_of_association_embedding :
    LeviSupercuspidalSameLeviFullReductionStatement.{u, v} := by
  intro hAssociation hAssociationUp hEmbedding k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N p l r hp hl hr hmul
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) :=
    leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) :=
    leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hρ hρsc
  refine ⟨?_, ?_⟩
  · exact leviSupercuspidalSameLeviComparisonFromAssociation hAssociation
      k G hG P M N p l r hp hl hr hmul ρ hρ hρsc
  · intro σ hσ hsub
    obtain ⟨Q, L, U, q, lQ, rQ, hq, hlQ, hrQ, hmulQ, hs⟩ :=
      hEmbedding k G hG σ hσ
    have := hlQ.isConnectedReductive.isAffineHom
    let : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
    have : LocallyCompactSpace (rationalPoints L) :=
      leviPoints_locallyCompactSpace q lQ hq hlQ
    have : NonarchimedeanGroup (rationalPoints L) :=
      leviPoints_nonarchimedeanGroup q lQ hq hlQ
    obtain ⟨_, _, ρ', hρ', hρ'sc, _, f, hf⟩ := hs
    exact exists_sameLevi_embedding_of_common_constituent hAssociationUp hG
      p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ
      ρ ρ' hρ hρsc hρ' hρ'sc σ hσ hsub ⟨SmoothRep.ofHom f, hf⟩

end Langlands.Aubert.General.RepresentedParabolic
