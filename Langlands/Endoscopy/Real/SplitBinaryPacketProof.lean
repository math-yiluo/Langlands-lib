import Langlands.Endoscopy.Real.SplitBinaryPacketStatement
import Langlands.Endoscopy.Real.SplitBinaryCentralizerProof
import Langlands.Weil.RealAbelianizationProof
import Langlands.Endoscopy.Real.RankOneFibreProof
import Langlands.Endoscopy.Real.EvenOuterPacketProof

namespace Langlands.Endoscopy.Real

universe d

/-- For a stable split binary section, the refined and arbitrary-extension sums
both equal the corrected trace of the unique matching character line. -/
theorem splitBinaryPacket : SplitBinaryPacketStatement.{d} :=
  SplitBinaryPacketStatement.of_line splitBinaryCentralizer
    Weil.Archimedean.RealWeil.abelianization rankOneFibre evenOuterPacket

end Langlands.Endoscopy.Real
