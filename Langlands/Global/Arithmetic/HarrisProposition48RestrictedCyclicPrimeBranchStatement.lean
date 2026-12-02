import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Automorphic.Unramified.RestrictedCyclicRegularInductionStatement

/-!
# The prime branch of Proposition 4.8 with restricted regular cyclic induction

The exact-stabilizer prime branch with multiplicity of the induction for Harris (1998),
Proposition 4.8, with the restricted form of regular cyclic induction
(`RestrictedCyclicRegularInductionStatement`) in the place of
`CyclicRegularInductionStatement`, without `CyclicRegularOrbitLiftStatement`, and with the
distinctness of the Mackey components asked only of constituents that are supercuspidal at
the places above the auxiliary place and above its complex conjugate
(`Proposition48Problem.HasDistinctSupercuspidalMackeyComponents`). The module defines the
restricted prime branch and proves that `HasDistinctMackeyComponents` implies
`HasDistinctSupercuspidalMackeyComponents`.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open NumberField Langlands.Automorphic Langlands.Automorphic.Unramified
open LocalFactor.CommonClosure Langlands.GaloisRepresentation
open AdelicFunctoriality

namespace Proposition48Problem

/-- Mackey constituents of different double cosets that are supercuspidal above the
auxiliary conjugate pair have different local components above the auxiliary place. For
`a`, `a'` in different classes of `Gal(L/D) \ Gal(L/E) / Gal(L/E')`, cuspidal realizations
`T`, `U` of the same `GL_(r+1)` over `D` with unitary central characters, weakly induced
from the Mackey characters of `a` and `a'` and with supercuspidal components at a place
`wc` of `D` above the complex conjugate of `Ps.v`, and spectral presentations `P`, `P'` of
`T`, `U` whose components at a place `w` of `D` above `Ps.v` are supercuspidal: these two
components are not isomorphic. This is `HasDistinctMackeyComponents` with the four
supercuspidality hypotheses added. -/
def HasDistinctSupercuspidalMackeyComponents (Q : Proposition48Problem.{uF})
    (D : IntermediateField Q.E Q.L) : Prop :=
  letI : CompactSpace (AdeleQuotient D) := compactSpace_adeleQuotient D
  ∀ a a' : Q.L ≃ₐ[Q.E] Q.L,
    DoubleCoset.mk D.fixingSubgroup (Q.conjugateField 1).fixingSubgroup a ≠
      DoubleCoset.mk D.fixingSubgroup (Q.conjugateField 1).fixingSubgroup a' →
    ∀ (r : ℕ) (T U : CuspidalOperatorRealization D r),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter U →
      Q.IsMackeyConstituent.{uF, uV} D a T.isoClass →
      Q.IsMackeyConstituent.{uF, uV} D a' U.isoClass →
      ∀ (w : FinitePlacesAbove D Q.Ps.v)
        (wc : FinitePlacesAbove D (conjPlace Q.E Q.Ps.v)),
        T.isoClass.HasSupercuspidalComponent.{0, uV} wc.1 →
        U.isoClass.HasSupercuspidalComponent.{0, uV} wc.1 →
        ∀ (P : CuspidalSpectralPresentation.{0, uV} T)
          (P' : CuspidalSpectralPresentation.{0, uV} U),
          (P.localComponent w.1).IsSupercuspidal →
          (P'.localComponent w.1).IsSupercuspidal →
          (P.localComponent w.1).isoClass ≠ (P'.localComponent w.1).isoClass

/-- The distinctness for all constituents implies the distinctness for the constituents
that are supercuspidal above the auxiliary conjugate pair. -/
theorem HasDistinctMackeyComponents.hasDistinctSupercuspidalMackeyComponents
    {Q : Proposition48Problem.{uF}} {D : IntermediateField Q.E Q.L}
    (h : Q.HasDistinctMackeyComponents.{uF, uV} D) :
    Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D :=
  fun a a' ha r T U hT hU hTa hUa w _ _ _ P P' _ _ => h a a' ha r T U hT hU hTa hUa w P P'

end Proposition48Problem

/-- `Proposition48ExactStabilizerMultiplicityPrimeBranchStatement` with the restricted
regular cyclic induction `RestrictedCyclicRegularInductionStatement` in the place of
`CyclicRegularInductionStatement`, without the premise
`CyclicRegularOrbitLiftStatement`, and with
`HasDistinctSupercuspidalMackeyComponents` in the place of `HasDistinctMackeyComponents`.
The other premises and the body are unchanged. -/
def Proposition48RestrictedCyclicPrimeBranchStatement : Prop :=
  Harris1998Theorem12CuspidalMultiplicityStatement.{0, uV, uV} →
  CuspidalSpectralRigidityStatement.{0, uV} →
  Proposition48IsobaricInvarianceStatement.{uV} →
  RestrictedCyclicRegularInductionStatement.{0, 0, uV, uV} →
  CyclicWeakInductionSupercuspidalStatement.{0, 0, uV, uV} →
  RestrictedCyclicWeakBaseChangeComplexPlaceStatement.{0, 0, uV, uV} →
  CuspidalComplexParameterBridgeTCStatement.{0} →
    ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.IsPrimeCyclicStep D →
      Nat.card (Q.MackeyIndex D) = Module.finrank Q.E D →
      Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D →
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
