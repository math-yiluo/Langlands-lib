import Langlands.Automorphic.Unramified.RestrictedCyclicWeakBaseChangeSupercuspidalStatement
import Langlands.Global.Arithmetic.HarrisProposition48ChildComplexParametersStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightStatement

/-!
# Named-input reduction of the singleton branch with Theorem 1.2 with multiplicity

Statements only, for the singleton branch of the induction of Harris (1998),
Proposition 4.8, in the form that takes Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`, after Henniart 2001, §5.5).

* `Proposition48MultiplicitySingletonBranchTCReductionStatement`: the descent selection
  with multiplicity, the totally complex supercuspidality reflection B5r, the statement of
  the complex-place parameters of a one-place child with three of its premises, and the
  regular highest weight of a class with the induced parameters imply the unchanged
  totally complex singleton target `Proposition48MultiplicitySingletonBranchTCStatement`.
* `Proposition48MultiplicitySingletonBranchOfTCStatement`: the totally complex singleton
  target implies the unrestricted singleton target
  `Proposition48MultiplicitySingletonBranchStatement`.

Nothing is proved here.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- Named-input reduction of the totally complex singleton branch with Theorem 1.2 with
multiplicity. The inputs are the descent selection with multiplicity (Henniart 2001,
§§5.9–5.12), the totally complex supercuspidality reflection B5r for a cuspidal weak base
change supercuspidal at two places, the statement of the complex-place parameters of a
one-place child together with its premises other than Euler constituent recovery (a
conjunct of the target's totally complex rigidity premise), and the regular highest weight
of a class with the complex-place parameters induced from a spaced character. The
conclusion is the unchanged target `Proposition48MultiplicitySingletonBranchTCStatement`. -/
def Proposition48MultiplicitySingletonBranchTCReductionStatement : Prop :=
  Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
  RestrictedCyclicWeakBaseChangeSupercuspidalTCStatement.{0, 0, uV, uV} →
  CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
  CyclicWeakBaseChangeComplexPlaceTCStatement.{0, 0, uV, uV} →
  IsobaricHeckeComplexPlaceParameterTCStatement.{0, uV} →
  Proposition48AuxiliaryChildComplexParametersStatement.{uF, uV} →
  Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV}

/-- The totally complex singleton branch with Theorem 1.2 with multiplicity implies the
unrestricted one. The unrestricted target's premises give those of the totally complex
target: the totally complex spectral rigidity and isobaric invariance are the theorems
`cuspidalSpectralRigidityTC` and `proposition48IsobaricInvarianceTC`, and the totally
complex cyclic stable descent is the specialization of the unrestricted one. The two
targets have the same body. -/
def Proposition48MultiplicitySingletonBranchOfTCStatement : Prop :=
  Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV} →
  Proposition48MultiplicitySingletonBranchStatement.{uF, uV}

end Langlands.Global.Harris
