import Langlands.Endoscopy.Global.GlobalKGroupExistence
import Langlands.Stabilization.Geometric.Descent.PureProduct
import Langlands.Stabilization.Geometric.LocalAlgebraicPointDensityProof
import Langlands.Stabilization.Geometric.UnramifiedModelProof

/-! # Global K-groups through a prescribed quasi-split component -/

open Langlands.Stabilization.Conventions Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

/-- Construction with the prescribed component, closure maps and hyperspecial levels. -/
theorem globalKGroupExistence : GlobalKGroupExistenceStatement :=
  Descent.PureFamily.global_of_local_inputs localAlgebraicPointDensity unramifiedModel

end Langlands.Endoscopy.Global
