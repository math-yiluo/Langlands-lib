import Langlands.Stabilization.Descent.DescentReciprocal

/-! # Uniqueness of the inner coefficients in the descent expansion -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters
open StableParameters DescentRefinement DescentCorrection DescentComparison DescentMarking
open scoped Classical

universe u v w z s

namespace DescentTriangular

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (R : P.Places)

abbrev Family := ∀ i : S.Inner, P.Values i.val

/-- The linear expansion with a variable family of inner distributions. -/
def sum (d : Family P) (i : S.I) : P.Values i :=
  P.transferred i (fun j => d (S.child i j)) +
    if h : (S.input i).X.QuasiSplitInner then d ⟨i, h⟩ else 0

/-- Test the expansion on the domain of VII.3.3. -/
def Matches (d : Family P) : Prop :=
  ∀ i x, (R i).Good x → x ∉ (P.data i).exceptional →
    (P.data i).invariant x = sum P d i x

/-- Uniform induction hypothesis for the triangular uniqueness argument. -/
def Below (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {W : Finset (Place K)} {T : System.{u} K W}
    (Q : T.Parameters) (A : Q.Places) (d : Family Q),
    Q.RootComparison A → InnerExclusion (S := T) → Matches Q A d →
    ∀ i : T.Inner, T.rank i < n → ∀ x, (A i.val).Good x → Q.SA i x = d i x

/-- The comparisons for every good, nonexceptional parameter. The same
family of centralizers is used at every occurrence. -/
def Realizations (D : P.Centralizers) : Prop :=
  ∀ i x, (R i).Good x → x ∉ (P.data i).exceptional →
  ∃ H : ∀ j, Chambers (P.data j).source,
    let E : Expansion.{u} F V := ⟨S, P, R, D, i, H⟩
    ∃ L : E.Torus, (∀ j, ContinuousWeyl (P.data j).source) ∧ E.FiniteClasses x ∧
      ∀ p ∈ (H i).fibre x, ∀ f : (S.input i).ordinary.Q,
        ∃ (B : Data.{u,v,w,z} L p) (M : Nonstandard.Presentations.{s}),
          M.Below (S.input i).X.dimSC ∧ B.Geometry ∧ Arithmetic B f ∧ Local B f M

end DescentTriangular

open DescentTriangular DescentReciprocal

/-- The triangular reduction of VII.3.4 applied to the calculation of
VII.5–8. Includes the precise criterion for the original VII.3.3. -/
def DescentTriangularStatement : Prop :=
  ParameterPlacesStatement.{u} →
  (∀ n, Below.{u} n → Below.{u} (n+1)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (d : Family P),
    P.RootComparison R → InnerExclusion (S := S) → Matches P R d →
    (∀ i : S.Inner, ∀ x, (R i.val).Good x → P.SA i x = d i x) ∧
    (∀ i x, (R i).Good x → sum P d i x = P.AE i x)) ∧
  (ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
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
      (P : S.Parameters) (R : P.Places) (D : P.Centralizers),
      P.RootComparison R → InnerExclusion (S := S) → Realizations.{u,v,w,z,s} P R D →
      Matches P R (value P R D) ∧
      (∀ i : S.Inner, ∀ x, (R i.val).Good x → P.SA i x = value P R D i x ∧
        (S.input i.val).IsStable (P.SA i x)) ∧
      (∀ i x, (R i).Good x → x ∉ (P.data i).exceptional →
        P.AE i x = (P.data i).invariant x) ∧
      (P.VII33Statement R D ↔ ∀ i : S.Inner, ∀ x, (R i.val).Good x →
        components P D i x = 1 ∨ P.descended R D i x = 0))

end Langlands.Stabilization.Descent
