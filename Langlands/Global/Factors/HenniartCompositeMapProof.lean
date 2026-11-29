import Langlands.Global.Factors.HenniartCompositeMapStatement
import Langlands.Global.Factors.RelativeIsometryOperationProof
import Langlands.Global.Factors.RelativeIsometryFactorProof
import Langlands.Global.Factors.HenniartCompositeOperationProof
import Langlands.Global.Factors.HenniartCompositeFactorProof

/-!
# Henniart's 3.8 for the composite map at `K`: assembly

`henniartCompositeMapStatement_of_inputs` derives
`Langlands.Global.PoleComparison.HenniartCompositeMapStatement` from the two
statements on the isometry `T` at `F_v` (`RelativeIsometryOperationStatement`,
`RelativeIsometryFactorStatement`) and the two transport statements to `K`
(`HenniartCompositeOperationStatement`, `HenniartCompositeFactorStatement`).
`henniartCompositeMapProperties` applies it to the Library's proofs of the four
statements.
-/

set_option autoImplicit false

universe uF uK uW uP uE

namespace Langlands.Global.PoleComparison

/-- Assembly of Henniart's 3.8: the statements at `F_v` give the operation and
factor bundles of `T`, and the transport statements carry them to the composite
map at `K`. -/
theorem henniartCompositeMapStatement_of_inputs
    (hOp : RelativeIsometryOperationStatement.{uF, uW, uP})
    (hFac : RelativeIsometryFactorStatement.{uF, uW, uP, uE})
    (hCOp : HenniartCompositeOperationStatement.{uF, uK, uW, uP})
    (hCFac : HenniartCompositeFactorStatement.{uF, uK, uW, uP, uE}) :
    HenniartCompositeMapStatement.{uF, uK, uW, uP, uE} := by
  intro F E _ _ _ _ _ _ _ c hc v ψ hψ T hT p _ h K f
  exact ⟨hCOp F E c v T hT (hOp F E c hc v ψ hψ T hT) p h K f,
    hCFac F E c v T (hFac F E c hc v ψ hψ T hT) p h K f⟩

/-- Henniart (2000), 3.8: under the certified pole comparisons at a finite
place `v`, for every generated positive isometry `T` between the relative Weil
and automorphic images at `v` and every `ℚ_p`-algebra isomorphism `K ≅ F_v`,
the composite map at `K` has all properties of 3.8 (a)–(c). -/
theorem henniartCompositeMapProperties :
    HenniartCompositeMapStatement.{uF, uK, uW, uP, uE} :=
  henniartCompositeMapStatement_of_inputs relativeIsometryOperation
    relativeIsometryFactor henniartCompositeOperation henniartCompositeFactor

end Langlands.Global.PoleComparison
