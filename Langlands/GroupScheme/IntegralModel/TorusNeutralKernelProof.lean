import Langlands.GroupScheme.IntegralModel.TorusNeutralKernel
import Langlands.Geometry.Building.Kottwitz.TorusKernelProof
import Langlands.Geometry.Building.UnramifiedStabilizerDescent
import Langlands.BruhatTits.IntegralModels.RelativeComponentFunctoriality
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriModelAssembly
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusIwahoriConnectedImageProof
import Langlands.BruhatTits.IntegralModels.UnramifiedTorusConnectedBoundProof
import Langlands.GroupScheme.IntegralModel.SmoothHomExtensionProof

/-! # Neutral integral points via the norm subgroup -/

noncomputable section
namespace Langlands.GroupScheme.IntegralModel

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable
open Langlands.Geometry.Building Langlands.Geometry.Building.Kottwitz GaloisPointComparison

universe u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The integral points of the relative identity component are exactly the
kernel of the Kottwitz map on the unramified coefficient points. -/
theorem torusNeutralKernel : TorusNeutralKernelStatement.{u} := by
  intro F _ _ _ _ T hT U D hD
  let TK := (CommGroupScheme.baseChange (baseMap F U)).obj T
  have hTK : IsTorus TK.toGrp := hT.baseChange (K := U)
  have : IsAffine TK.X.left := torusIsAffine U TK hTK
  obtain ⟨L, hfin, hgal, hsplit⟩ := exists_finiteGalois_splitting F U TK hTK
  have hL : IsSplitTorus (baseChanged U L TK.toGrp) := hsplit
  refine Eq.trans (le_antisymm ?_ ?_) (torusKottwitzKernel F F T hT L hL)
  · exact unramifiedTorusConnectedBound F TK L hL D.neutral D.neutral_smooth
      D.neutral_geometricallyConnected
  obtain ⟨S, W, n, hW, hconn, hn⟩ := unramifiedTorusIwahoriConnectedImage F TK L hL
  have hb : torusNormIwahori U L (intermediateValuation F L) TK ≤ D.full.integralPoints := by
    rw [hD, characterValuationKernel_eq_of_isEquiv (MaximalUnramified.valuation_isEquiv F)]
    exact torusNormIwahori_le_characterValuationKernel _ _ (intermediateValuation_conjugate F L) TK
  obtain ⟨φ⟩ := exists_hom_of_map_integralPoints_le smoothHomExtension F hW hn hb
  have : GeometricallyConnected W.group.X.hom := hconn
  rw [← hn]
  rintro _ ⟨x, hx, rfl⟩
  exact (D.toNeutral φ).map_mem_integralPoints hx

end Langlands.GroupScheme.IntegralModel
