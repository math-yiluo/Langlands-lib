import Langlands.Representation.Aubert.General.RationalCorollary110bAssembly
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof
import Langlands.Representation.Aubert.General.RationalRankOneJacquetModulesProof
import Langlands.Representation.Aubert.General.RationalRankOneSelfAssociationProof

/-! # Aubert's Corollary 1.10(b) on actual rational points -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Reducible normalized induction from an irreducible cuspidal
representation of a maximal standard Levi has length two. The signed
Aubert operator exchanges the constituent classes in exact K₀. -/
theorem rationalCorollary110b :
    RationalCorollary110bStatement.{u, v} :=
  rationalCorollary110bFromRankOneInputs.{u, v}
    rationalRankOneSelfAssociation.{u, v}
    rationalRankOneJacquetModules.{u, v}
    rationalInducedK0WeylConjugacy.{u, v}

end Langlands.Aubert.General.RationalPointFamily
