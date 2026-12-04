import Langlands.Geometry.Building.KPConcaveMoyPrasadModelExistenceReduction
import Langlands.BruhatTits.IntegralModels.ConcaveCellStep

/-! # Smooth integral models at finite concave depths

The residue step of the cell factorization holds for all building data, so the cell
factorization holds at every nonnegative concave depth and every finite concave depth function
has a smooth integral model.
-/

universe u

open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

/-- The residue step of the cell factorization holds for all building data. -/
theorem cellFactorizationStepStatement : CellFactorizationStepStatement.{u} := by
  intro F _ _ _ _ G _ B hT x
  exact cellFactorizationStep B hT x

/-- **The concave cell factorization.** An element of `G(K)_{x,g}` that is an ordered product
of depth-zero factors has its factors at depth `g`. -/
theorem depthMoyPrasadCellFactorization : DepthMoyPrasadCellFactorizationStatement.{u} :=
  depthMoyPrasadCellFactorization_of_step cellFactorizationStepStatement

/-- **Smooth integral models at finite concave depths** (Kaletha–Prasad, Theorem 8.5.2,
existence clause). -/
theorem unramifiedConcaveModelExistence : UnramifiedConcaveModelExistenceStatement.{u} :=
  unramifiedConcaveModelExistence_of_cellFactorizationStep cellFactorizationStepStatement

end Langlands.Geometry.Building
