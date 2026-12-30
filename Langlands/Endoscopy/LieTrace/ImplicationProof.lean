import Langlands.Endoscopy.LieTrace.OrbitalHoweProof
import Langlands.Endoscopy.LieTrace.ColumnSpanProof
import Langlands.Endoscopy.LieTrace.ColumnTransferProof
import Langlands.Endoscopy.LieTrace.ComparisonReductionProof
import Langlands.Endoscopy.LieTrace.ImageReductionProof
import Langlands.Endoscopy.LieTrace.OrdinarySupportProof
import Langlands.Endoscopy.LieTrace.ToralCoverageProof
import Langlands.Endoscopy.LieTrace.NonstandardSupportProof
import Langlands.Endoscopy.LieKernel.WeilProof
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Endoscopy.LieKernel.RegularProof

/-! # Local Lie algebra transfer from the two Fourier kernel comparisons -/

namespace Langlands.Endoscopy.LieTrace
open LieKernel
universe u

/-- A bounded family of rows has exactly the image spanned by regular kernel columns. -/
private theorem boundedImage : BoundedImageStatement.{u} :=
  imageReduction columnSpan orbitalHowe FourierProof.testFourier RegularProof.regular

/-- Ordinary transfer with the specified relative factors. -/
theorem ordinaryImplication : OrdinaryImplicationStatement.{u} :=
  comparisonReduction.{u}.1 columnTransfer weil boundedImage ordinaryBounds

/-- Both directions of normalized transfer for a nonstandard Levi triple. -/
theorem nonstandardImplication : NonstandardImplicationStatement :=
  comparisonReduction.{0}.2 columnTransfer weil boundedImage toralCoverage nonstandardBounds

end Langlands.Endoscopy.LieTrace
