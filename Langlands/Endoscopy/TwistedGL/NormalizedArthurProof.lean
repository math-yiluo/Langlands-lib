import Langlands.Endoscopy.TwistedGL.NormalizedArthurReduction
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Assembly
import Langlands.Endoscopy.GenericIntertwining.BlockTwistedProof
import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetProof
import Langlands.Endoscopy.TwistedGL.ArthurComparisonProof
import Langlands.Endoscopy.TwistedGL.RecoverRowMatchProof
import Langlands.Endoscopy.TwistedGL.RowNormalizationProof
import Langlands.Endoscopy.TwistedGL.LeviQuotientNormalizationProof

namespace Langlands.Endoscopy.TwistedGL

open GenericIntertwining.BlockModels

universe u v z

set_option maxHeartbeats 750000 in
/-- AGIKMS Theorem 1.9.1 in the ordered string model. For every normalized
choice of outer block maps the twisted value equals every Arthur descent. -/
theorem normalizedArthur : NormalizedArthurStatement.{u,v,z} :=
  normalizedArthur_of_inputs.{u,v,z} jacquetExistence.{u,max u v} twistedWhittaker.{u,v,z}
    temperedFromJacquet.{u,v,z} arthurComparison.{u,v,z} recoverRowMatch.{u,v,z}
    rowNormalization.{u,v,z} leviQuotientNormalization.{u,v,z}

end Langlands.Endoscopy.TwistedGL
