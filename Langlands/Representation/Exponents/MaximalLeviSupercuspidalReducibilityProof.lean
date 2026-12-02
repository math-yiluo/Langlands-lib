import Langlands.Representation.Exponents.MaximalLeviSupercuspidalReducibilityFromInputsProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.Representation.Exponents.SupercuspidalUnitaryCentralCharacterUnitarizableProof
import Langlands.Representation.Exponents.MaximalLeviSupercuspidalInductionEndomorphismProof
import Langlands.Representation.Exponents.MaximalLeviSupercuspidalInductionHomProof
import Langlands.Representation.Exponents.MaximalLeviUnitarizableConstituentProof

/-! # Renard VII.1.3: reducibility of inductions from supercuspidals of maximal Levis

Renard 2026, VII.1.3, Theorem (printed pp.224–226, PDF pp.230–232). Let `P = MN` be an actual
maximal proper rational parabolic of a connected reductive group `G` over a nonarchimedean
local field, and `ρ` an irreducible supercuspidal representation of `M(F)`. If `i_P^G ρ` is
reducible, then some `g ∈ G(F)` outside `M(F)` normalizes `M`, and `ρ^g` is isomorphic to `ρ`
twisted by an unramified character of `M(F)` with positive real values.

The proof applies `maximalLeviSupercuspidalReducibilityFromInputs`, which derives the theorem
from eleven statements, to the Library's proofs of these eleven statements.
-/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- **Renard VII.1.3, Theorem.** For every actual maximal proper rational parabolic `P = MN`
of a connected reductive group over a nonarchimedean local field, and every irreducible
supercuspidal smooth representation `ρ` of `M(F)` whose normalized induction is reducible,
some `g ∈ G(F)` outside the Levi image normalizes the Levi through an automorphism `φ` of `M`,
and `ρ ∘ φ(F)⁻¹` is isomorphic to `ρ` twisted by an unramified character of `M(F)` with
positive real values. Field universe `u` and carrier universe `v` are independent. -/
theorem maximalLeviSupercuspidalReducibility :
    MaximalLeviSupercuspidalReducibilityStatement.{u, v} :=
  maximalLeviSupercuspidalReducibilityFromInputs
    parabolicDynamic
    CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, v}
    CuspidalSupport.rationalPointsIrreducibleAdmissible.{u, max u v}
    arbitraryParabolicQuotientCompact
    RationalPointFamily.rationalReductiveUnimodularity
    standardCocharacter
    parabolicRootPresentationExistence
    supercuspidalUnitaryCentralCharacterUnitarizable
    maximalLeviSupercuspidalInductionEndomorphism
    maximalLeviSupercuspidalInductionHom
    maximalLeviSupercuspidalUnitarizableConstituent

end Langlands.Aubert.General.RepresentedParabolic
