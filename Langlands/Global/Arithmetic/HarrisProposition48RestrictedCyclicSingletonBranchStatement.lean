import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement

/-!
# The singleton branch of Proposition 4.8 with restricted cyclic stable descent

The exact-stabilizer singleton branches with multiplicity of the induction for Harris (1998),
Proposition 4.8, with the restricted form of cyclic stable descent
(`RestrictedCyclicStableDescentStatement`) in the place of `CyclicStableDescentStatement`:
`Proposition48RestrictedCyclicSingletonBranchStatement`, the new form of
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement` (with the
restricted supercuspidal descent B5r), and
`Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement`, the new form of
`Proposition48ExactStabilizerMultiplicitySingletonBranchStatement` (with the supercuspidal
descent B5). The other premises and the bodies are unchanged. Proposition definitions only.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.GaloisRepresentation
open LocalFactor.CommonClosure

/-- `Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement` with the
restricted cyclic stable descent `RestrictedCyclicStableDescentStatement` in the place of
`CyclicStableDescentStatement`. The other premises and the body are unchanged. -/
def Proposition48RestrictedCyclicSingletonBranchStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} →
  CuspidalSpectralRigidityStatement.{0, uV} →
  Proposition48IsobaricInvarianceStatement.{uV} →
  RestrictedCyclicStableDescentStatement.{0, 0, uV, uV} →
  RestrictedCyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} →
  RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} →
  CuspidalComplexParameterBridgeTCStatement.{0} →
    ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.IsPrimeCyclicStep D →
      Nat.card (Q.MackeyIndex D) = 1 →
      (∀ a : Q.L ≃ₐ[Q.E] Q.L,
        ∃ (R : Proposition48Problem.{uF}) (ν : HeckeCharacter R.E)
          (χs : FieldCharacter R.F R.F') (r : ℕ)
          (S T : CuspidalOperatorRealization R.E r),
          Q.IsAuxiliaryMackeyChild D a R ∧
          R.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank Q.E Q.E' - 1) ∧
          Module.finrank R.E R.E' = Q.mackeyRank D a ∧
          R.inductionDegree < Q.inductionDegree ∧
          R.IsAuxiliaryParityNormalization (Module.finrank Q.E Q.E' - 1) ν χs ∧
          R.IsUntwistedSolution.{uF, uV} ν S T ∧
          R.HasInducedComplexPlaceParameters S.isoClass) →
      Q.HasParameterSolution.{uF, uV}

/-- `Proposition48ExactStabilizerMultiplicitySingletonBranchStatement` with the restricted
cyclic stable descent `RestrictedCyclicStableDescentStatement` in the place of
`CyclicStableDescentStatement`. The other premises, among them the supercuspidal descent
`CyclicWeakBaseChangeSupercuspidalStatement`, and the body are unchanged. -/
def Proposition48RestrictedCyclicSupercuspidalDescentSingletonBranchStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} →
  CuspidalSpectralRigidityStatement.{0, uV} →
  Proposition48IsobaricInvarianceStatement.{uV} →
  RestrictedCyclicStableDescentStatement.{0, 0, uV, uV} →
  CyclicWeakBaseChangeSupercuspidalStatement.{0, 0, uV, uV} →
  RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} →
  CuspidalComplexParameterBridgeTCStatement.{0} →
    ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.IsPrimeCyclicStep D →
      Nat.card (Q.MackeyIndex D) = 1 →
      (∀ a : Q.L ≃ₐ[Q.E] Q.L,
        ∃ (R : Proposition48Problem.{uF}) (ν : HeckeCharacter R.E)
          (χs : FieldCharacter R.F R.F') (r : ℕ)
          (S T : CuspidalOperatorRealization R.E r),
          Q.IsAuxiliaryMackeyChild D a R ∧
          R.IsAuxiliaryExactStabilizerValidAtParity (Module.finrank Q.E Q.E' - 1) ∧
          Module.finrank R.E R.E' = Q.mackeyRank D a ∧
          R.inductionDegree < Q.inductionDegree ∧
          R.IsAuxiliaryParityNormalization (Module.finrank Q.E Q.E' - 1) ν χs ∧
          R.IsUntwistedSolution.{uF, uV} ν S T ∧
          R.HasInducedComplexPlaceParameters S.isoClass) →
      Q.HasParameterSolution.{uF, uV}

end Langlands.Global.Harris
