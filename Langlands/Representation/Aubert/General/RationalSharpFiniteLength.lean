import Langlands.Representation.Aubert.General.RationalSharpFiniteLengthProof
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof

/-!
# Finite length of the actual rational terminal cokernel

For every connected reductive group over a nonarchimedean local field, with the
actual standard parabolic, Levi and unipotent point families of a maximal split
torus and a generic cocharacter, the actual terminal cokernel `E#` of the
normalized complex of a finite-length smooth representation `E` has finite
length (`RationalSharpFiniteLengthStatement`). This is the finite-length input of
Aubert, Corollaire 3.9 (a).

The proof applies the reduction `rationalSharpFiniteLengthStatement_of_dynamic`
to the two dynamic finite-length theorems, Renard VI.6.2
(`dynamicInductionFiniteLength`) and Renard VI.6.4
(`dynamicJacquetFiniteLength`), taken at the carrier universe `max (u + 1) v`.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **Finite length of `E#` on the actual rational points.** For every standard
index `I` and every finite-length smooth complex representation `E` of `G(k)`
with carrier in `Type (max (u + 1) v)`, the actual terminal cokernel of the
normalized complex of `E` at `I` has finite length. The premises are exactly
those of `RationalSharpFiniteLengthStatement`. -/
theorem rationalSharpFiniteLength : RationalSharpFiniteLengthStatement.{u, v} :=
  rationalSharpFiniteLengthStatement_of_dynamic
    dynamicInductionFiniteLength.{u, max (u + 1) v}
    dynamicJacquetFiniteLength.{u, max (u + 1) v}

end Langlands.Aubert.General.RationalPointFamily
