import Langlands.Stabilization.Descent.DescentEndpointCharts

/-! # Empty local relevance before the covering calculation -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500
namespace Langlands.Stabilization.Descent

open Global StableParameters DescentRefinement DescentIndividual
open DescentComparison Endoscopy.Weighted.OrbitalGerm Nonstandard Filter
open scoped Classical

universe u v z s

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The implication of VII.5.4 at the chosen class over the child
parameter. For the principal term relevance is required directly. -/
def LocalRelevance (E : Expansion.{u} F V) (relevant : Prop) :
    (j : E.Index) → Stab (E.B j) → Prop
  | .inl j, y => ∃ Q, y ∈ (E.P.data (E.S.child E.i j).val).fibre Q ∧
      ((∃ O, Q ∈ StableCorrespondence.endoscopicClasses (E.family.term j).charts O) → relevant)
  | .inr _, _ => relevant

/-- Stable rows of the transferred test along insertion at the child. -/
def ZeroTransfer (E : Expansion.{u} F V) (j : E.Index) (y : Stab (E.B j)) : Prop :=
  let D := E.D (E.child j) y
  let A := E.S.input (E.child j).val
  ∀ f : (E.S.input E.i).ordinary.Q, ∀ᶠ a in D.rows.near,
    A.stable.eval (D.rows.insert a) (A.stable.classOf (transfer E j f)) = 0

end DescentEndpoint

open DescentEndpoint

/-- Empty local relevance kills the contribution as a distribution and
allows the zero pair to be used with the actual transferred test. -/
def DescentEndpointEmptyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
    (h : B.Y.H),
    (IsEmpty (B.Y.Profiles h) ↔ ∃ a : V, IsEmpty (Relevant B.Y h a)) ∧
    ∀ t : L.J p B.Y B.π h, E.P.DescentGerms E.R E.D →
      LocalRelevance E (∀ a : V, Nonempty (Relevant B.Y h a)) (L.q t.val.1)
        t.val.2.val.classOf →
      IsEmpty (B.Y.Profiles h) →
        ZeroTransfer E (L.q t.val.1) t.val.2.val.classOf ∧
        L.contribution p t.val = 0 ∧
        ∀ {M : Presentations.{u}} (r : M.Row V), r.tests = 0 →
          CoveringApplication.Central.{u,v,z,s} B 0 h t.val r →
          ∀ f, CoveringApplication.Central.{u,v,z,s} B f h t.val r

end Langlands.Stabilization.Descent
