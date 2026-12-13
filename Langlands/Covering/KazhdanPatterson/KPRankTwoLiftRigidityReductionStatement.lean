import Langlands.Covering.KazhdanPatterson.KPRankTwoStrongMultiplicityOneStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftRigidityStatement
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportStatement
import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement

namespace Langlands.KazhdanPatterson

/-- The good regular support criterion, local character theorem and global multiplicity
one with common genuine components imply rigidity under equivalent linear lifts. -/
def KPRankTwoLiftRigidityReductionStatement : Prop :=
  KPGoodRegularSupportStatement → KPCharacterLocalIntegrabilityStatement →
    KPRankTwoStrongMultiplicityOneStatement → KPRankTwoLiftRigidityStatement

end Langlands.KazhdanPatterson
