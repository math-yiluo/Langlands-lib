import Langlands.Representation.Families.AdmissibleInducedIrreducibilityOpen
import Langlands.Representation.Families.RenardGenericIrreducibilityRemainingInputs
import Langlands.Representation.Families.InducedTwistQuotientExclusionProof
import Langlands.Representation.Families.InducedTwistQuotientPersistenceReduction
import Langlands.Representation.Families.IrreducibleInducedTwistExistenceReduction
import Langlands.Representation.CuspidalSupport.UniformAdmissibilityProof
import Langlands.Representation.Exponents.SupercuspidalUnitaryCentralCharacterUnitarizableProof
import Langlands.Representation.Exponents.LeviSecondAdjointnessProof
import Langlands.Representation.Plancherel.WallUnramifiedTwistSurjectivityProof
import Langlands.GroupScheme.Rational.ParabolicGalleryAvoidingProof

/-! # Irreducibility of induced unramified twists -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v

namespace Langlands.Renard.AlgebraicFamily

open Aubert.General Aubert.General.RepresentedParabolic GroupScheme

/-- Irreducibility of the normalized induced twist persists on a Zariski
principal neighborhood of any irreducible fiber (Renard VI.8.4). -/
theorem inducedIrreducibilityOpen : InducedIrreducibilityOpenStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M U p l r hp hl hr hmul ρ hρ
  exact admissibleInducedIrreducibilityOpen k G hG P M U p l r hp hl hr hmul ρ hρ
    (CuspidalSupport.rationalPointsIrreducibleAdmissible k M hl.isConnectedReductive ρ hρ)

/-- Induction of a supercuspidal representation is irreducible on a nonempty
principal open of unramified twists (Renard VI.8.5). -/
theorem genericInducedIrreducibility : GenericInducedIrreducibilityStatement.{u, v} :=
  genericInducedIrreducibility_of_remainingStatements inducedIrreducibilityOpen
    CuspidalSupport.rationalPointsIrreducibleAdmissible
    supercuspidalUnitaryCentralCharacterUnitarizable

/-- An irreducible admissible Levi representation has an unramified twist
whose normalized parabolic induction is irreducible. -/
theorem irreducibleInducedTwistExistence : IrreducibleInducedTwistExistenceStatement.{u, v} :=
  irreducibleInducedTwistExistence_of_quotientExponentStatements
    ⟨inducedTwistQuotientExclusion,
      inducedTwistQuotientPersistence_of_statements (genericInducedIrreducibility.{u, max u v})
        Plancherel.wallUnramifiedTwistSurjectivity
        GroupScheme.rationalParabolicGalleryAvoiding leviSecondAdjointness⟩

end Langlands.Renard.AlgebraicFamily
