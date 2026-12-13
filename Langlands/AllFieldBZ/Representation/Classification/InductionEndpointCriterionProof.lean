import Langlands.AllFieldBZ.Representation.Classification.InductionEndpointCriterionStatement
import Langlands.AllFieldBZ.Representation.Classification.EndpointTwist
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalEmbeddingProof

/-! # The endpoint criterion for essential square-integrability -/

namespace Langlands.AllFieldBZ.Classification

open Langlands.JacquetLanglands

universe uF uV

set_option maxHeartbeats 1000000 in
/-- The order of the two end exponents for all inducing data detects essential
square-integrability over any nonarchimedean local field. -/
theorem inductionEndpointCriterion (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    InductionEndpointCriterionStatement.{uF,uV} F T := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro n hn π hi
  let := T.generalLinearTopologicalGroup n
  let := centralQuotientMeasurableSpace F.Carrier n
  have := centralQuotientBorelSpace F.Carrier n
  change IsEssentiallySquareIntegrable π.representation ↔ Endpoint.Condition T π.representation
  constructor
  · rintro ⟨s, hs⟩
    rw [Endpoint.determinant_norm_eq T n] at hs
    apply Endpoint.condition_of_twist T _ (-s)
    obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F.Carrier n
    exact Endpoint.condition_of_square T μ (hs μ)
  · intro h
    have ha : π.IsAdmissible := (CuspidalSupport.cuspidalEmbedding F T n π hi).1
    obtain ⟨s, ⟨c⟩⟩ := Endpoint.unitary_twist T hn π.representation hi ha
    refine ⟨s, ?_⟩
    rw [Endpoint.determinant_norm_eq T n]
    let A := π.twist (T.determinantPowerCharacter n (-s))
      (T.isOpen_ker_determinantPowerCharacter n (-s))
    have hiA : A.IsIrreducible := (SmoothRep.isIrreducible_twist_iff _ _ π).mpr hi
    have haA : A.IsAdmissible := (SmoothRep.isAdmissible_twist_iff _ _ π).mpr ha
    have hstrict := Endpoint.strict_of_condition T hn A hiA haA c
      (Endpoint.condition_twist T π.representation (-s) h)
    intro μ _
    exact ⟨haA, c, Endpoint.memLp_two_of_strict T hn μ A.representation haA hstrict c⟩

end Langlands.AllFieldBZ.Classification
