import Langlands.Representation.Aubert.General.CanonicalRationalSharpFiniteLengthReductionProof
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.DynamicJacquetFiniteLengthProof

/-!
# Finite length of the canonical actual terminal cokernel

Aubert (1995), Corollaire 3.9 (a), finite-length part, on the canonical actual
rational-point families: for every connected reductive group over a
nonarchimedean local field, every standard `I` and every finite-length smooth `E`,
the actual terminal cokernel `E#` of the normalized complex has finite length.

The proof applies the reduction `canonicalRationalSharpFiniteLengthReduction` to
the two dynamic finite-length theorems `dynamicInductionFiniteLength`
(Renard VI.6.2) and `dynamicJacquetFiniteLength` (Renard VI.6.4), both taken at
carrier universe `max (u + 1) v`.
-/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- **Finite length of the canonical terminal cokernel** (Aubert 1995,
Corollaire 3.9 (a), finite-length part). For every nonarchimedean local field,
every connected reductive group with its maximal split torus, generic
cocharacter, canonical point topology and canonical standard parabolic, Levi and
unipotent families, every linear order on the simple roots, every standard `I` and
every finite-length smooth `E`, the actual terminal cokernel `E#` has finite
length. There is no hypothesis. -/
theorem canonicalRationalSharpFiniteLength :
    CanonicalRationalSharpFiniteLengthStatement.{u, v} :=
  canonicalRationalSharpFiniteLengthReduction.{u, v}
    dynamicInductionFiniteLength.{u, max (u + 1) v}
    dynamicJacquetFiniteLength.{u, max (u + 1) v}

end Langlands.Aubert.General.RationalPointFamily
