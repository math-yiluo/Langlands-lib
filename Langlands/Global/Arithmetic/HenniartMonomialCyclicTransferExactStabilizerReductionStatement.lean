import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement
import Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement
import Langlands.Automorphic.AssociatedUniquenessStatement

/-!
# The spaced monomial cyclic transfer from Proposition 4.8, Arthur–Clozel III.4.2(a) and uniqueness

The implication that derives `HenniartMonomialCyclicTransferExactStabilizerStatement` from three
statements of the literature: Harris 1998, Proposition 4.8, for one-place exact-stabilizer
problems with even real degree and spaced weights; Arthur–Clozel 1989, III.4.2(a); and the
uniqueness of the Weil side of Henniart 2000, §2.2. This file states the implication and does
not prove it.
-/

noncomputable section

universe uK uW uP

set_option autoImplicit false

namespace Langlands.Global

/-- Harris 1998, Proposition 4.8 for one-place exact-stabilizer valid spaced problems,
Arthur–Clozel 1989, III.4.2(a) (weak base change of a cuspidal representation not isomorphic
to its twist by the norm-kernel character), and the uniqueness up to equivalence of a
semisimple representation of a relative Weil group weakly associated with a cuspidal class
(Henniart 2000, §2.2) imply the cyclic transfer of monomial associations for characters with
the spaced exact-stabilizer datum of Proposition 4.8. -/
def HenniartMonomialCyclicTransferExactStabilizerReductionStatement : Prop :=
  Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
  Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP} →
  Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}

end Langlands.Global
