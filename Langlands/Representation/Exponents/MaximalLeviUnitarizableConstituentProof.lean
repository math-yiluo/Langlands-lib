import Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentLeafReduction
import Langlands.Representation.Exponents.MaximalLeviSupercuspidalLengthBoundProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Renard VII.1.3: the unitarizable-constituent step

Renard 2026, VII.1.3, proof (printed pp.224–226, PDF pp.230–232). Let `P = MN` be an actual
maximal proper rational parabolic and `ρ` an irreducible supercuspidal representation of
`M(F)` without a unitary central character. If `i_P ρ` is reducible and has a unitary central
character, one of its two constituents satisfies the sufficiency half of Casselman's
criterion (VII.1.2), so it is square-integrable modulo the centre and hence unitarizable
(IV.3.2); it is a subrepresentation or a quotient of `i_P ρ`.

The proof composes Library theorems: the length bound of Renard VI.5.4 (with V.4.8) gives
length two; the joint special-compact basis theorem (Renard V.5.1–V.5.2) gives the
sufficiency half of Casselman's criterion and, through Jacquet–Cartan data, Jacquet's
admissibility theorem (VI.2.2).
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- **Renard VII.1.3, unitarizable-constituent step.** For an actual maximal proper rational
parabolic `P = MN` and an irreducible supercuspidal `ρ` of `M(F)` with no unitary central
character, if `i_P ρ` is reducible and has a unitary central character, then it has an
irreducible unitarizable subrepresentation or quotient. Field universe `u` and carrier
universe `v` are independent. -/
theorem maximalLeviSupercuspidalUnitarizableConstituent :
    MaximalLeviSupercuspidalUnitarizableConstituentStatement.{u, v} :=
  maximalLeviSupercuspidalUnitarizableConstituent_of_positiveConstituent_sufficiency
    (maximalLeviSupercuspidalPositiveConstituent_of_levi
      (maximalLeviSupercuspidalExponentTransfer_of_geometricLemma representedGeometricLemma
        maximalLeviContainment)
      (maximalLeviSupercuspidalLeviPositiveConstituent_of_geometricLemma representedGeometricLemma
        (maximalLeviSupercuspidalLengthTwo_of_lengthBound
          maximalLeviSupercuspidalInductionLengthBound)
        maximalLeviConeComplement parabolicSelfNormalizer centerSplitComponentCompactness))
    (arbitraryParabolicCasselmanSufficiency_of_jointSpecialCompactBasis
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence)
    (rationalPointsIrreducibleAdmissible_of_jacquetCartanDatum
      (rationalPointsJacquetCartanDatum_of
        BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
        standardCocharacter standardParabolicOrder))

end Langlands.Aubert.General.RepresentedParabolic
