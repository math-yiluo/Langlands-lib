import Langlands.Stabilization.Descent.DescentScalar
import Langlands.Stabilization.Descent.DescentComparison

/-! # The effect of the component power on the descent expansion -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentMarking DescentRefinement DescentAssembly
open DescentIndividual DescentScalar DescentComparison Filter
open scoped Classical

universe u v w z s

namespace DescentCorrection

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} (L : E.Torus) (p : Pair E.C)

def order (t : L.Triple p) : ℕ :=
  Nat.card ((E.H (E.child (L.q t.1)).val).fix t.2.val)

/-- The excess from retaining the positive power of the source
component order, with the target pair weight divided out. -/
def excess : E.Space :=
  (weight (E.H E.i) p)⁻¹ • ∑ᶠ t : L.Triple p,
    (1 - ((order L p t : ℂ)^2)⁻¹) • L.contribution p t

variable {L p} (B : Data.{u,v,w,z} L p)

/-- Arithmetic inputs to VII.7–8 in the common coordinates. -/
def Arithmetic (f : (E.S.input E.i).ordinary.Q) : Prop :=
  (∀ h, B.P.GoodAway V (B.Y.A h)) ∧ B.Y.Comparisons ∧ (∀ d, (B.Y.m d).τ ≠ 0) ∧
  (∀ d, ∀ᶠ W in atTop, (∀ a, B.Z.Matches W d a) ∧ B.Z.Comparison W d) ∧
  (∀ d, ∀ᶠ W in atTop, B.classes.Formula (E.P.data E.i) f W d)

/-- The component presentation, the cover and the split volume at a
single triple. The coefficient formula and the contribution itself are
left to the scalar calculation. -/
def Covering (f : (E.S.input E.i).ordinary.Q) (h : B.Y.H) (t : L.Triple p)
    {M : Nonstandard.Presentations.{s}} (r : M.Row V) : Prop :=
  let j := L.q t.1
  let q := t.2.val
  let D := E.D (E.child j) q.classOf
  let K := E.H (E.child j).val
  let g := transfer E j f
  let a := numbers E D.model.ambient.tau j
  Regular E D.model.ambient.tau j ∧ a.child = D.model.ambient.tau ∧
  Nonempty ((E.B j).central q.mu ≃ (B.Y.o h).weyl) ∧
  (∃ vol : ℝ, B.Y.C = a.constant vol ∧
    (D.model.central.tau : ℂ)⁻¹ * D.stableUnipotent
      (D.descent ((E.S.input (E.child j).val).stable.classOf g)) = (vol : ℂ)⁻¹ * r.second) ∧
  ∃ (I G : Type) (_ : Group I) (_ : Group G)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) I)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) G)
    (U : DescentInclusion (absoluteGaloisGroup F) I G) (C : DescentComponents U),
    Nonempty (DescentFixed.Diagram K q C) ∧
    Nonempty (DescentXi.Projection (A := E.S.input (E.child j).val) D.epsilon C.Q)

def Local (f : (E.S.input E.i).ordinary.Q) (M : Nonstandard.Presentations.{s}) : Prop :=
  ∀ h (t : L.J p B.Y B.π h), ∃ (r : M.Row V) (A : Product B.Y h r),
    Nonstandard.inductionBound r.T < (E.S.input E.i).X.dimSC ∧
    Covering B f h t.val r ∧ A.Laws (fun x => B.rows h x t)

end DescentCorrection

open DescentCorrection

/-- The residual in the comparison at a stable parameter for the two
printed component powers, without any termwise vanishing hypothesis. -/
def DescentCorrectionStatement : Prop :=
  ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
  DescentRefinementStatement.{u} → DescentTriplesStatement.{u,v,w} →
  DescentRepresentativesStatement → DescentUniformStatement.{v,0,0} →
  DescentAssemblyStatement.{v,w} → DescentIdentityStatement.{z} →
  DescentEliminationStatement.{v,w,z} → DescentCoverStatement.{v,w,z} →
  DescentComponentsStatement → DescentFixedStatement → DescentConjugacyStatement →
  DescentFinalStatement.{v,w,z} → DescentXiStatement.{u} → DescentXiLiftStatement →
  DescentScalarStatement.{u,v,w,s} → Nonstandard.NonstandardSubstitutionStatement.{s} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
    (∀ i, ContinuousWeyl (E.P.data i).source) → E.FiniteClasses x →
    (∀ p ∈ (E.H E.i).fibre x, ∀ f : (E.S.input E.i).ordinary.Q,
      ∃ (B : Data.{u,v,w,z} L p) (M : Nonstandard.Presentations.{s}),
        M.Below (E.S.input E.i).X.dimSC ∧ B.Geometry ∧ Arithmetic B f ∧ Local B f M) →
    let S := (E.H E.i).fibre x
    let A := (E.P.data E.i).invariant x
    let d := ∑ᶠ p ∈ S, excess L p
    (∀ p ∈ S, L.refined p = A + excess L p) ∧
    E.P.expansion E.R E.D E.i x = A + (Nat.card S : ℂ)⁻¹ • d ∧
    (A = E.P.expansion E.R E.D E.i x ↔ d = 0)

end Langlands.Stabilization.Descent
