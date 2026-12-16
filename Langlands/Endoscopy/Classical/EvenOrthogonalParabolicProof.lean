import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalPairNormalizer
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlagProof
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicComponentProof
import Langlands.Endoscopy.Classical.EvenOrthogonalBlockLevi
import Langlands.Endoscopy.Classical.EvenOrthogonalWingLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalBinaryParabolicProof

/-! # Standard parabolics of the even orthogonal group on field points -/

namespace Langlands.Endoscopy.EvenOrthogonal

universe u v

/-- Standard flags, determinant components and Levi products over characteristic-zero
fields, with the torus comparison over any extension splitting the binary plane. -/
theorem parabolicStatement : ParabolicStatement.{u,v} :=
  ⟨pairNormalizerStatement.{u,v}, standardFlagStatement.{u}, parabolicComponentStatement.{u},
    blockLevi.{u}, wingLevi.{u}, binaryParabolic.{u}⟩

end Langlands.Endoscopy.EvenOrthogonal
