import Langlands.Geometry.Building.QuasiSplitChevalleyAffineRootsStatement
import Langlands.Geometry.Building.QuasiSplitChevalleyZeroValueAssembly
import Langlands.Geometry.Building.QuasiSplitChevalleySimpleZeroValue
import Langlands.Geometry.Building.QuasiSplitChevalleyMultipliableZeroValue

/-! # The R1 affine-root levels and the specialness of a quasi-split Chevalley point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

set_option autoImplicit false

/-- **KP Fact 6.5.1(1) and Proposition 6.4.11 at the Chevalley point.** -/
theorem quasiSplitChevalleyAffineRoots : QuasiSplitChevalleyAffineRootsStatement.{u} := by
  intro k K _ _ _ _ _ G _ v hv hH B P hj hjc
  refine IntegerValuationBuildingData.affineRoots_and_isSpecialPoint_of_simple hv hH P B hj hjc
    fun α a hα => ?_
  by_cases h2 : 2 • a ∈ relativeRoots B.i
  · exact B.hasZeroRootValue_chevalleyPoint_of_simple_of_two_mem hv hH P hj hjc α a hα h2
  · exact Or.inl (B.hasZeroRootValue_chevalleyPoint_of_simple_of_two_not_mem hv hH P hj hjc α a hα
      h2)

end Langlands.Geometry.Building
