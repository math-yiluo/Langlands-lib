import Langlands.Stabilization.Descent.DescentReciprocal
import Langlands.Stabilization.Descent.DescentOuter
import Langlands.Stabilization.Descent.DescentRootPlaces
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # Fixed cosets and agreement of the two descent formulas -/

noncomputable section
set_option autoImplicit false
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients TwistedElliptic DescentReciprocal
open GeometricCoefficients.System.Parameters

universe u

namespace DescentNeutral

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- A geometric point whose Galois differences are in the identity
component is itself in the identity component. -/
def Test {A : Input F V} (a : A.Point) : Prop :=
  ∀ g : Geom (Input.fullGroup (A := A) a),
    (∀ σ : Gal F, g⁻¹ * (σ • g) ∈ DescentXi.connected (A := A) a) →
    g ∈ DescentXi.connected (A := A) a

variable {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)

/-- The component test only on the support of the auxiliary distributions. -/
def OnSupport : Prop :=
  ∀ (i : S.Inner) x, (R i.val).Good x → P.descended R D i x ≠ 0 →
    Test (A := S.input i.val) (D i x).epsilon

def ConnectedOnSupport : Prop :=
  ∀ (i : S.Inner) x, (R i.val).Good x → P.descended R D i x ≠ 0 →
    ConnectedSpace (Input.fullGroup (A := S.input i.val) (D i x).epsilon).X.left

end DescentNeutral

open DescentNeutral

/-- A criterion for the positive component convention, conditional on
the reciprocal formula and the invariant comparison off the exceptional locus. -/
def DescentNeutralStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (a : A.Point), (Nat.card (Input.FixedXi (A := A) a) = 1 ↔ Test (A := A) a) ∧
      (ConnectedSpace (Input.fullGroup (A := A) a).X.left → Test (A := A) a)) ∧
  (DescentReciprocalStatement.{u,0,0,0,0} → DescentOuterStatement.{u} →
    DescentRootPlacesStatement.{u} → ParameterPlacesStatement.{u} →
    ParameterDescentStatement.{u} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
      (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.OutsideChanges R),
      DescentRootPlaces.Charts L →
      (∀ (i : S.Inner) x, (R i.val).Good x → P.SA i x = value P R D i x) →
      (∀ i x, (R i).Good x → x ∉ (P.data i).exceptional → P.AE i x = (P.data i).invariant x) →
      (P.VII32Statement R D ↔ OnSupport P R D) ∧
      (P.VII33Statement R D ↔ P.VII32Statement R D) ∧
      (ConnectedOnSupport P R D → P.VII32Statement R D ∧ P.VII33Statement R D))

end Langlands.Stabilization.Descent
