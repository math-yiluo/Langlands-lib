import Langlands.Global.AdelicEisensteinConstantTermPartsReduction
import Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationProof
import Langlands.Global.AdelicEisensteinFamilyImaginaryAutomorphyProof
import Langlands.Global.AdelicEisensteinPartsRegularExpansionProof
import Langlands.Global.AdelicEisensteinPartsConstantTermMeromorphyProof
import Langlands.Global.AdelicPolynomialOrbitRegularContinuationProof
import Langlands.Global.AdelicBruhatLabelRealPartProof
import Langlands.Global.AdelicBruhatSlopeContractionProof

/-! # Splitting of constant terms of Eisenstein series at imaginary parameters

The proof applies `eisensteinConstantTermPartsReduction` to relative Eisenstein continuation
and to the six results on automorphy, regular expansions, meromorphy, specialization and
Bruhat exponents. The target formalizes Lapid (2011), (12), (13) and Corollary 2, using the
sign assertion of Lemma 6.
-/

namespace Langlands.Global

/-- The two automorphic parts of an Eisenstein constant term, with uniform exponent bounds. -/
theorem eisensteinConstantTermParts : EisensteinConstantTermPartsStatement :=
  eisensteinConstantTermPartsReduction
    relativeEisensteinImaginaryContinuation
    eisensteinFamilyImaginaryAutomorphy
    eisensteinPartsRegularExpansion
    eisensteinPartsConstantTermMeromorphy
    polynomialOrbitRegularContinuation
    bruhatLabelRealPart
    bruhatSlopeContraction

end Langlands.Global
