import Langlands.Representation.Families.InducedTwistIrreducibilityProof
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIrreducibilityReduction
import Langlands.Representation.Aubert.General.RationalSameLeviGenericIsoFromIrreducibilityProof
import Langlands.Representation.Aubert.General.RationalInducedWeylGenericIsoReduction
import Langlands.Representation.Aubert.General.RationalFiniteLengthAdmissibleProof
import Langlands.Representation.Aubert.General.DynamicLeviFiniteLengthAdmissibleProof

/-! # Weyl conjugacy of normalized induction on exact K₀ -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

open Langlands.Renard.AlgebraicFamily

/-- Two normalized inductions with the same actual standard Levi are
irreducible on a common principal open of twists. -/
theorem rationalSameLeviGenericInductionIrreducibility :
    RationalSameLeviGenericInductionIrreducibilityStatement.{u, v} :=
  rationalSameLeviGenericInductionIrreducibility_of_inputs
    inducedIrreducibilityOpen irreducibleInducedTwistExistence

/-- The two normalized inductions are isomorphic on a principal open of
twists, using a generically nonzero intertwiner. -/
theorem rationalSameLeviGenericInductionIso :
    RationalSameLeviGenericInductionIsoStatement.{u, v} :=
  rationalSameLeviGenericInductionIso_of_irreducibility
    rationalSameLeviGenericInductionIrreducibility

/-- Normalized induction commutes with the Weyl transport of inducing
classes on the exact finite-length Grothendieck groups. -/
theorem rationalInducedK0WeylConjugacy : RationalInducedK0WeylConjugacyStatement.{u, v} :=
  rationalInducedK0WeylConjugacy_of_genericIso
    (rationalPointsFiniteLengthAdmissible.{u, max (u + 1) v})
    (dynamicLeviFiniteLengthAdmissible.{u, max (u + 1) v})
    (rationalSameLeviGenericInductionIso.{u, max (u + 1) v})

end Langlands.Aubert.General.RationalPointFamily
