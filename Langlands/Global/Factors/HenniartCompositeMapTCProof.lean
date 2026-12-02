import Langlands.Global.Factors.PoleComparisonTCStatement
import Langlands.Global.Factors.HenniartCompositeMapProof

/-!
# Henniart's 3.8 for the composite map over totally complex base fields

A proof of `Langlands.Global.PoleComparison.HenniartCompositeMapTCStatement`, the totally
complex form of Henniart (2000), §3.8 (a)–(c), for the composite map at a p-adic field `K`.
It is the special case of the unrestricted `henniartCompositeMapProperties` for totally
complex base fields.
-/

set_option autoImplicit false

universe uF uK uW uP uE

namespace Langlands.Global.PoleComparison

/-- **Henniart (2000), 3.8, totally complex form**: over a totally complex base field, under
the certified pole comparisons, for every generated positive isometry `T` and every
`ℚ_p`-algebra isomorphism `K ≅ F_v`, the composite map at `K` has all properties of
3.8 (a)–(c). The unrestricted theorem `henniartCompositeMapProperties` applies; the instance
`[NumberField.IsTotallyComplex F]` is not used. -/
theorem henniartCompositeMapTC :
    HenniartCompositeMapTCStatement.{uF, uK, uW, uP, uE} := by
  intro F E _ _ _ _ _ _ _ _ c hc v ψ hψ T hT p _ h K f
  exact henniartCompositeMapProperties.{uF, uK, uW, uP, uE} F E c hc v ψ hψ T hT p h K f

end Langlands.Global.PoleComparison
