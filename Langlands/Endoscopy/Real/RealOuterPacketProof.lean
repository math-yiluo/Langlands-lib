import Langlands.Endoscopy.Real.RealOuterPacketStatement
import Langlands.Endoscopy.Real.OrthogonalSectionProof
import Langlands.Weil.CommutingSemisimplicityProof
import Langlands.Endoscopy.Real.OrthogonalBlockExistenceProof
import Langlands.Endoscopy.Real.OrthogonalBlockCentralizerProof
import Langlands.Endoscopy.Real.OrthogonalBlockQuotientProof
import Langlands.Endoscopy.Real.EvenOuterPacketProof

namespace Langlands.Endoscopy.Real

universe w s d i j

/-- For stable real Weil sections with finite dual centralizer, the corrected
refined sum agrees with the unique weighted extension sum at any lift of the
same outer pairing class. -/
theorem realOuterPacket : RealOuterPacketStatement.{w, s, d, i, j} :=
  RealOuterPacketStatement.of_blocks orthogonalSection commutingSemisimplicity
    orthogonalBlockExistence orthogonalBlockCentralizer orthogonalBlockQuotient evenOuterPacket

end Langlands.Endoscopy.Real
