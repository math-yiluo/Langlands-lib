import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerStatement
import Langlands.Global.Arithmetic.HarrisProposition48AuxiliaryExactStabilizerSpacedStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement
import Langlands.Automorphic.AssociatedUniquenessStatement

/-!
# The spaced monomial cyclic transfer from Proposition 4.8, restricted III.4.2(a) and uniqueness

The implication that derives `HenniartMonomialCyclicTransferExactStabilizerStatement` from
Harris 1998, Proposition 4.8, for one-place exact-stabilizer problems with even real degree
and spaced weights; Arthur–Clozel 1989, III.4.2(a), restricted to cusps supercuspidal at a
pair of conjugate places that are weak automorphic inductions of unitary Hecke characters
(`RestrictedCyclicPrimeIsobaricLiftStatement`); and the uniqueness of the Weil side of
Henniart 2000, §2.2. It is `HenniartMonomialCyclicTransferExactStabilizerReductionStatement`
with its second premise restricted. This file states the implication and does not prove it.
-/

noncomputable section

universe uK uW uP

set_option autoImplicit false

namespace Langlands.Global

/-- Harris 1998, Proposition 4.8 for one-place exact-stabilizer valid spaced problems,
Arthur–Clozel 1989, III.4.2(a) for cusps over a CM field that are supercuspidal at a finite
place and at its complex conjugate and are weak automorphic inductions of unitary Hecke
characters, and Henniart 2000, §2.2 (uniqueness of the Weil side) imply the cyclic transfer
of monomial associations for characters with the spaced exact-stabilizer datum of
Proposition 4.8. -/
def HenniartMonomialCyclicTransferRestrictedCyclicReductionStatement : Prop :=
  Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP} →
  Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP} →
  Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerStatement.{uK, uW, uP}

end Langlands.Global
