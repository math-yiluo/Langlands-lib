import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationKFiniteFromGlobal

/-! # The rank-two Whittaker residue from global continuation and local factorization -/

namespace Langlands.KazhdanPatterson

universe u

/-- Sufficient compact-finite hypotheses for the rank-two residue assertion without a
nonvanishing hypothesis on the exceptional residue. -/
def KPRankTwoWhittakerResidueLocalFactorizationReduction : Prop :=
  KPEisensteinContinuationKFiniteStatement.{u} →
  KPEisensteinWhittakerContinuationKFiniteStatement.{u} →
  KPExceptionalResidueKFiniteStatement.{u} →
  KPExceptionalResidueLocalFactorizationKFiniteStatement.{u} →
  KPRankTwoWhittakerResidueStatement.{u}

theorem kpRankTwoWhittakerResidue_of_localFactorization :
    KPRankTwoWhittakerResidueLocalFactorizationReduction.{u} := by
  intro hE hW hR hF
  exact kpRankTwoWhittakerResidue_of_component_or_factorization hE
    (kpFiniteWhittakerContinuationKFinite_of_eisensteinWhittakerContinuationKFinite hW)
    hR (.inr hF)

end Langlands.KazhdanPatterson
