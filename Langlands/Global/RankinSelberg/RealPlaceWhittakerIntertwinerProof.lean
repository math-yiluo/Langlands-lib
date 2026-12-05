import Langlands.Global.RankinSelberg.RealPlaceWhittakerBridge
import Langlands.Global.RankinSelberg.RealPlaceWhittakerAnalyticProof

/-!
# The per-map Whittaker intertwiner premise at a real place

A proof of `Langlands.Global.RankinSelbergGlobal.RealPlaceWhittakerIntertwinerStatement`: the
Library's reduction `realPlaceWhittakerIntertwinerReduction` (module `RealPlaceWhittakerBridge`)
applied to the analytic premise `realPlaceWhittakerAnalytic` (module
`RealPlaceWhittakerAnalyticProof`). See the paired Markdown.
-/

universe u

namespace Langlands.Global.RankinSelbergGlobal

/-- **Per-map intertwiner premise.** Let `T` be an actual cuspidal realization of `GL_(r+1)`
over a number field `F`, `ψ` a unitary character of the adeles trivial on `F` whose component
at the real place `w` is `ψ_a`, `A` a `(𝔤, K)`-map at `w` from the `O(r+1)`-finite standard
module of a list `d` of real blocks into `T`, and `b` a finite adelic point. Then the
map `f ↦ (g ↦ W_(A f)(ι_w(g) b))` (global Whittaker functions for `ψ`) is a Whittaker
intertwiner for `ψ_a`, and the same map for `ψ⁻¹` is one for `ψ_(-a)`. -/
theorem realPlaceWhittakerIntertwiner : RealPlaceWhittakerIntertwinerStatement.{u} :=
  realPlaceWhittakerIntertwinerReduction realPlaceWhittakerAnalytic

end Langlands.Global.RankinSelbergGlobal
