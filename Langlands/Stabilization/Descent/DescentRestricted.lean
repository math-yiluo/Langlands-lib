import Langlands.Stabilization.Descent.DescentSupported

/-! # Comparison from descent data on the four-condition locus -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters
open StableParameters DescentRefinement DescentCorrection DescentComparison DescentMarking
open DescentTriangular DescentReciprocal
open scoped Classical

universe u v w z s

namespace DescentRestricted

/-- Require the descent comparison data of VII.5–8 only at parameters
surviving the four tests of VII.3.7 and outside the exceptional set. -/
def OnLocus {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)
    (L : P.SplitModels D) (K : P.Characters) : Prop :=
  ∀ i x, P.DescentLocus R D L K i x → x ∉ (P.data i).exceptional →
  ∃ H : ∀ j, Chambers (P.data j).source,
    let E : Expansion.{u} F V := ⟨S, P, R, D, i, H⟩
    ∃ T : E.Torus, (∀ j, ContinuousWeyl (P.data j).source) ∧ E.FiniteClasses x ∧
      ∀ p ∈ (H i).fibre x, ∀ f : (S.input i).ordinary.Q,
        ∃ (B : Data.{u,v,w,z} T p) (M : Nonstandard.Presentations.{s}),
          M.Below (S.input i).X.dimSC ∧ B.Geometry ∧ Arithmetic B f ∧ Local B f M

end DescentRestricted

/-- Restrict the realization and the test of component agreement, while
retaining the comparisons on the full good locus. -/
def DescentRestrictedStatement : Prop :=
  TransferSupportStatement.{u} → LevelComparisonStatement.{u} →
  EllipticSupportStatement.{u} → DiagramCharacterStatement.{u} → DescentCasesStatement.{u} →
  DescentSupportedStatement.{u} → ParameterPlacesStatement.{u} → DescentTriangularStatement.{u,v,w,z,s} →
  ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
  DescentRefinementStatement.{u} → DescentTriplesStatement.{u,v,w} →
  DescentRepresentativesStatement → DescentUniformStatement.{v,0,0} →
  DescentAssemblyStatement.{v,w} → DescentIdentityStatement.{z} →
  DescentEliminationStatement.{v,w,z} → DescentCoverStatement.{v,w,z} →
  DescentComponentsStatement → DescentFixedStatement → DescentConjugacyStatement →
  DescentFinalStatement.{v,w,z} → DescentXiStatement.{u} → DescentXiLiftStatement →
  DescentScalarStatement.{u,v,w,s} → Nonstandard.NonstandardSubstitutionStatement.{s} →
  DescentCorrectionStatement.{u,v,w,z,s} → DescentReciprocalStatement.{u,v,w,z,s} →
  CentralizerDescentStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D)
    (K : P.Characters), P.RootComparison R → InnerExclusion (S := S) →
    P.SupportData R D L K → DescentRestricted.OnLocus.{u,v,w,z,s} P R D L K →
    (∀ i : S.Inner, ∀ x, (R i.val).Good x →
      P.SA i x = value P R D i x ∧ (S.input i.val).IsStable (P.SA i x) ∧
      (¬ P.DescentLocus R D L K i.val x → P.SA i x = 0)) ∧
    (∀ i x, (R i).Good x → P.AE i x = DescentReciprocal.expansion P R D i x ∧
      (¬ P.DescentLocus R D L K i x → P.AE i x = 0) ∧
      (x ∉ (P.data i).exceptional → P.AE i x = (P.data i).invariant x)) ∧
    (P.VII33Statement R D ↔ ∀ i : S.Inner, ∀ x, P.DescentLocus R D L K i.val x →
      components P D i x = 1 ∨ P.SA i x = 0)

end Langlands.Stabilization.Descent
