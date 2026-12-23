import Langlands.Endoscopy.LieTrace.OrbitalHowe
import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.LieKernel.Fourier
import Langlands.Endoscopy.LieKernel.Regular

/-! # Analytic inputs to the image of orbital integrals on bounded families -/

namespace Langlands.Endoscopy.LieTrace
open LieKernel
universe u

/-- Fourier inversion, regularity and Howe finiteness suffice for the bounded image identity
via the abstract criterion for the simultaneous image of linear forms on tests. -/
def ImageReductionStatement : Prop :=
  ColumnSpanStatement.{u,u} → OrbitalHoweStatement.{u} → TestFourierStatement.{u} →
    RegularStatement.{u} → BoundedImageStatement.{u}

end Langlands.Endoscopy.LieTrace
