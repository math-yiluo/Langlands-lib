import Langlands.Global.RankinSelberg.ComplexPlaceWhittakerAnalyticProof

/-!
# The per-map Whittaker intertwiner premise at a complex place

Proof of `ComplexPlaceWhittakerIntertwinerStatement` (module `ComplexPlaceWhittakerBridge`): the
conditional reduction `complexPlaceWhittakerIntertwinerReduction` applied to the analytic premise
`complexPlaceWhittakerAnalytic`. See the paired Markdown.
-/

universe u

namespace Langlands.Global.RankinSelbergGlobal

/-- **Per-map intertwiner premise.** For an actual cuspidal realization `T` of `GL_(r+1)` over a
number field, a unitary adelic character `ψ` trivial on `F` with component `ψ_a` at the complex
place `w`, a `(𝔤, K)`-map `A` at `w` and a finite adelic point `b`, the map
`f ↦ (g ↦ W_(A f)(ι_w(g) b))` is a Whittaker intertwiner for `ψ_a`, and the same map for `ψ⁻¹`
is one for `ψ_(-a)`. -/
theorem complexPlaceWhittakerIntertwiner : ComplexPlaceWhittakerIntertwinerStatement.{u} :=
  complexPlaceWhittakerIntertwinerReduction.{u} complexPlaceWhittakerAnalytic.{u}

end Langlands.Global.RankinSelbergGlobal
