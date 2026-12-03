import Langlands.Global.Arithmetic.HenniartGlobalizationExactStabilizerTC
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-! # Relative globalization from the spaced exact-stabilizer proposition -/

set_option autoImplicit false

universe uK uQ uW uP

namespace Langlands.Global

open ClassFieldTheory.Global.RelativeWeilGroup

/-- Henniart's relative globalization from Proposition 4.8 over CM bases of even real
degree, with weight gaps at least two and Harris's exact stabilizer condition. -/
def HenniartGlobalizationExactStabilizerSpacedStatement : Prop :=
  Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
    RelativeGaloisGlobalization.{uK, uQ, uW, uP}

/-- The five local inputs of `HenniartGlobalizationExactStabilizerReductionStatement`
give the globalization from the spaced Harris proposition. -/
def HenniartGlobalizationExactStabilizerSpacedReductionStatement : Prop :=
  LocalClassField.CommonClosureReciprocityExistence.{uK} →
    LocalInducedRestrictionStatement.{uW, 0} →
    AssociatedCentralCharacterStatement.{0, uW, uP} →
    AssociatedSupercuspidalInductionStatement.{0, uW, uP, uP} →
    LocalTransferReciprocityStatement.{0} →
    HenniartGlobalizationExactStabilizerSpacedStatement.{uK, uQ, uW, uP}

/-- Globalization retaining a totally complex base, with spaced character realization
and Henniart's associated supercuspidal induction over totally complex fields. -/
def HenniartGlobalizationExactStabilizerSpacedTCReductionStatement : Prop :=
  HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uK, 0, 0, 0} →
    LocalClassField.CommonClosureReciprocityExistence.{uK} →
    LocalInducedRestrictionStatement.{uW, 0} →
    AssociatedCentralCharacterStatement.{0, uW, uP} →
    AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
    LocalTransferReciprocityStatement.{0} →
    Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
    RelativeGaloisGlobalizationTC.{uK, uQ, uW, uP}

end Langlands.Global
