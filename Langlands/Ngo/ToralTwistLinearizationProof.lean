import Langlands.Ngo.ToralTwist.Assemble
import Langlands.Ngo.ChevalleyRestrictionProof
import Langlands.Ngo.KostantCoordinatesProof

universe u v w z

namespace Langlands.Ngo

/-- Weighted linearization of the twisted toral quotient in arbitrary outer frames. -/
theorem toralTwistLinearization : ToralTwistLinearizationStatement.{u,v,w,z} :=
  toralTwistLinearization_of_split chevalleyRestriction kostantCoordinates

end Langlands.Ngo
