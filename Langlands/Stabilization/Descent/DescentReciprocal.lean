import Langlands.Stabilization.Descent.DescentCorrection

/-! # The reciprocal component convention before the torus refinement -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients StableParameters DescentMarking DescentRefinement
open DescentCorrection DescentComparison
open scoped Classical

universe u v w z s

namespace DescentReciprocal

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)

/-- Fixed geometric components at the chosen rational representative. -/
def components (i : S.Inner) (y : (P.data i.val).Param) : ℕ :=
  Nat.card (Input.FixedXi (A := S.input i.val) (D i y).epsilon)

/-- Retain the same representative, descent map and support conditions.
The square removes the positive component factor and inserts its inverse. -/
def value (i : S.Inner) : P.Values i.val :=
  fun y => ((components P D i y : ℂ)^2)⁻¹ • P.descended R D i y

/-- A separate comparison expression with the same weighted transfers
and the same principal term convention as `System.Parameters.expansion`. -/
def expansion (i : S.I) : P.Values i :=
  P.transferred i (fun j => value P R D (S.child i j)) +
    if h : (S.input i).X.QuasiSplitInner then value P R D ⟨i, h⟩ else 0

end DescentReciprocal

open DescentReciprocal

/-- Unfold the inverse square on the actual centralizer, and identify
the transfer expression with the average after subtracting the excess. -/
def DescentReciprocalStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (i : S.Inner)
    (y : (P.data i.val).Param),
    ((D i y).model.Elliptic → (R i.val).GoodLevel y →
      value P R D i y = (components P D i y : ℂ)⁻¹ • DescentXi.base (D i y)) ∧
    (value P R D i y = P.descended R D i y ↔
      components P D i y = 1 ∨ P.descended R D i y = 0)) ∧
  (ChamberParametersStatement → ChamberFibreStatement → DescentMarkingStatement.{0} →
    DescentRefinementStatement.{u} → DescentTriplesStatement.{u,v,w} →
    DescentComponentsStatement → DescentFixedStatement → DescentXiStatement.{u} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      (E : Expansion.{u} F V) (L : E.Torus) (x : Stab E.C),
      (∀ i, ContinuousWeyl (E.P.data i).source) → E.FiniteClasses x →
      (∀ p ∈ (E.H E.i).fibre x, ∃ (B : Data.{u,v,w,z} L p)
        (M : Nonstandard.Presentations.{s}), Local B 0 M) →
      let A := (E.P.data E.i).invariant x
      let T := (E.H E.i).fibre x
      (∀ p ∈ T, ∀ t : L.Triple p, order L p t =
        components E.P E.D (E.child (L.q t.1)) t.2.val.classOf) ∧
      expansion E.P E.R E.D E.i x =
        (Nat.card T : ℂ)⁻¹ • ∑ᶠ p ∈ T, (L.refined p - excess L p) ∧
      ((∀ p ∈ T, L.refined p = A + excess L p) → A = expansion E.P E.R E.D E.i x))

end Langlands.Stabilization.Descent
