import Langlands.Stabilization.Descent.DescentEndpoint
import Langlands.Stabilization.Descent.DescentReciprocal

/-! # Averaging the adjusted contributions over a chamber fibre -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentMarking DescentRefinement
open DescentCorrection DescentComparison DescentReciprocal Nonstandard
open scoped Classical

universe u v w z s

namespace DescentEndpoint

/-- The comparison hypotheses at the actual parameter, for every test. -/
def Compared {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C) : Prop :=
  (∀ i, ContinuousWeyl (E.P.data i).source) ∧ E.FiniteClasses x ∧
  ∀ p ∈ (E.H E.i).fibre x, ∀ f : (E.S.input E.i).ordinary.Q,
    ∃ (B : Data.{u,v,w,z} L p) (M : Presentations.{s}),
      B.Geometry ∧ Arithmetic B f ∧ Rows B f M (fun r => r.second = r.first)

/-- Chamber counting, evaluation and the individual adjusted sum. -/
def FibreInputs : Prop :=
  ChamberParametersStatement ∧ ChamberFibreStatement ∧ DescentMarkingStatement.{0} ∧
  DescentRefinementStatement.{u} ∧ DescentTriplesStatement.{u,v,w} ∧
  DescentRepresentativesStatement ∧ DescentUniformStatement.{v,0,0} ∧
  DescentAssemblyStatement.{v,w} ∧ DescentIdentityStatement.{z} ∧
  DescentEliminationStatement.{v,w,z} ∧ DescentCoverStatement.{v,w,z} ∧
  DescentComponentsStatement ∧ DescentFixedStatement ∧ DescentConjugacyStatement ∧
  DescentFinalStatement.{v,w,z} ∧ DescentXiStatement.{u} ∧ DescentXiLiftStatement ∧
  DescentScalarStatement.{u,v,w,s} ∧ DescentEndpointStatement.{u,v,w,z,s}

end DescentEndpoint

open DescentEndpoint

/-- The invariant distribution at a parameter is the reciprocal expansion
under row comparison, with the original excess kept term by term. -/
def DescentEndpointFibreStatement : Prop :=
  FibreInputs.{u,v,w,z,s} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
    Compared.{u,v,w,z,s} E L x →
    let S := (E.H E.i).fibre x
    let A := (E.P.data E.i).invariant x
    (∀ p ∈ S, ∀ t : L.Triple p, order L p t =
      components E.P E.D (E.child (L.q t.1)) t.2.val.classOf) ∧
    (∀ p ∈ S, L.refined p = A + excess L p) ∧
    expansion E.P E.R E.D E.i x =
      (Nat.card S : ℂ)⁻¹ • ∑ᶠ p ∈ S, (L.refined p - excess L p) ∧
    A = expansion E.P E.R E.D E.i x

end Langlands.Stabilization.Descent
