import Langlands.Representation.Aubert.General.CanonicalRationalSharpSupportRetentionReductionProof
import Langlands.Representation.CuspidalSupport.RationalWholeCuspidalDecompositionProof

/-! # Proof of canonical Sharp support retention -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Retention of the support type by the canonical actual terminal cokernel: for
every connected reductive group over every nonarchimedean local field, with the
canonical standard families, every standard `I` and every smooth `E` in the
actual support category `Alg({I})`, the terminal cokernel `E#` lies again in
`Alg({I})`. The published reduction from Renard VI.3.5 is applied to the proof
of the whole-category cuspidal decomposition at carrier universe
`max (u + 1) v`. -/
theorem canonicalRationalSharpSupportRetention :
    CanonicalRationalSharpSupportRetentionStatement.{u, v} :=
  canonicalRationalSharpSupportRetentionReduction.{u, v}
    CuspidalSupport.rationalWholeCuspidalCategoryDecomposition.{u, max (u + 1) v}

end Langlands.Aubert.General.RationalPointFamily
