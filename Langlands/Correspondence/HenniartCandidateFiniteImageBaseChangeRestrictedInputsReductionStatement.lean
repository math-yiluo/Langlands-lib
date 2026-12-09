import Langlands.Galois.Harris1998MultiplicityStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement
import Langlands.Correspondence.HenniartCandidateBaseChangeFiniteImageReductionStatement

/-!
# Finite-image compatibility from two restricted global inputs

A conditional statement: Harris (1998), Theorem 1.2, in Henniart's form with multiplicity,
and regular cyclic automorphic induction restricted to cusps supercuspidal at a conjugate
pair of places (Arthur–Clozel 1989, Lemma III.6.4 with Theorem III.6.2), both with number
fields and presentations in universe `0`, imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`. The implication is a
relative adaptation, to a cyclic step of prime degree, of the construction of candidates
in Henniart (2000), §§3.3–3.8, their stability (§§4.1–4.3) and their extension by
unramified twists (§4.4), with the global input of Harris (1998), Proposition 4.8,
obtained from the two inputs; it is not a statement of these papers. Proposition
definition only.
-/

set_option autoImplicit false

universe uK uW uV

namespace Langlands.Henniart

/-- Finite-image compatibility from two global inputs: Harris's Theorem 1.2 with
multiplicity and restricted regular cyclic induction, with number fields and global
presentations in universe `0`. The universes of the conclusion are those of the local
fields (`uK`), of the Weil representation carriers (`uW`) and of the local automorphic
carriers (`uV`). -/
def CandidateFiniteImageBaseChangeRestrictedInputsReductionStatement : Prop :=
  GaloisRepresentation.Harris1998Theorem12CuspidalMultiplicityStatement.{0, 0, 0} →
  Automorphic.Unramified.RestrictedCyclicRegularInductionStatement.{0, 0, 0, 0} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}

end Langlands.Henniart
