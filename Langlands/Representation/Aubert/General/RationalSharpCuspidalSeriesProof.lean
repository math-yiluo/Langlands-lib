import Langlands.Representation.Aubert.General.RationalSharpCuspidalSeriesReduction
import Langlands.Representation.Aubert.General.RationalSharpSupportRetentionProof
import Langlands.Representation.Aubert.General.RationalSharpIrreducibleProof

/-! # Cuspidal-series retention by the actual terminal cokernel -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- For `E` in the cuspidal series of the standard Levi `L_I`, the terminal
cokernel `E#` lies in the cuspidal series of an associated standard Levi `L_{I'}`.
The conclusion includes an actual rational point `n` witnessing the association
and the equivalence `x ∈ L_{I'} ↔ n⁻¹ * x * n ∈ L_I` for every rational point `x`.
The theorem proves the whole rational-point proposition at independent
universes `u` and `v`. -/
theorem rationalSharpCuspidalSeries :
    RationalSharpCuspidalSeriesStatement.{u, v} :=
  rationalSharpCuspidalSeriesReduction.{u, v}
    rationalSharpSupportRetention.{u, v}
    rationalSharpIrreducible.{u, v}

end Langlands.Aubert.General.RationalPointFamily
