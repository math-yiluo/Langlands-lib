import Langlands.Global.AdelicAutomorphicExponentDecompositionProof
import Langlands.Global.AdelicEisensteinProperSourceBruhatExponentReduction
import Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof

/-! # Nonunitary exponents of the proper-source Bruhat summands

Lapid 2011, (13) and Lemma 6: the sum of the Bruhat summands of the constant term of an
Eisenstein series with proper source intersection has a finite affine exponent expansion
whose offsets have nonzero real part. -/

namespace Langlands.Global

/-- **Nonunitary exponents of the proper-source Bruhat summands** (Lapid 2011, (13) and
Lemma 6). The reduction `eisensteinProperSourceBruhatExponentReduction` is applied to the
finite exponent decomposition of automorphic functions and to the strict signs of the
normalized exponents of proper constant terms of square-integrable inducing forms. -/
theorem eisensteinProperSourceBruhatExponent : EisensteinProperSourceBruhatExponentStatement :=
  eisensteinProperSourceBruhatExponentReduction automorphicExponentDecomposition.{0}
    squareIntegrableConstantTermExponentSigns

end Langlands.Global
