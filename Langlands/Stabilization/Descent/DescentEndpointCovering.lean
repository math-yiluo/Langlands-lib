import Langlands.Stabilization.Descent.DescentEndpointCharts

/-! # Covering at one fixed row before comparison of the two coefficients -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentRefinement DescentIndividual DescentComparison
open DescentCorrection Endoscopy.Weighted.OrbitalGerm Nonstandard
open scoped Classical

universe u v z s

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C} {M : Presentations.{u}}

/-- The local identifications and the first tensor suffice for the support argument. -/
def FirstTensor (r : M.Row V) : Prop :=
  ∃ j x, r.model.D.Identifies j ∧ r.model.C.Realizes r.model.D.first r.model.D.dg x

/-- For an empty set of profiles take the zero source test. Otherwise use
the expansion with the same pullback as the covering model. -/
def ExpansionData (B : Data.{u,v,u,z} L p) (h : B.Y.H) (t : L.J p B.Y B.π h)
    {r : M.Row V} (U : CoveringChart.Coordinates r) (A : Product B.Y h r) : Prop :=
  (IsEmpty (B.Y.Profiles h) ∧ r.tests.val.1 = 0) ∨
  ∃ N : CoveringBranches.Terms U B.Y h, A.pull = N.pull ∧
    N.Normalization (fun x => B.rows h x t) ∧ N.Realizes ∧ N.factors.Orbital

end DescentEndpoint

open DescentEndpoint

/-- At a given triple and a given pair of tests, obtain the two covering
formulas independently of the equality of the two row evaluations. -/
def DescentEndpointCoveringStatement : Prop :=
  CoveringCentralizerStatement.{u,s} → CoveringChartStatement.{u} →
  CoveringGermStatement.{u} → Local.NonstandardGermStatement →
  CoveringSpecializationStatement.{u,s,0} → CoveringSpecializationStatement.{u,s,v} →
  CoveringStableStatement.{u,s} → DescentIdentityStatement.{u} →
  CoveringEndoscopicStatement.{0} → Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
    (f : (E.S.input E.i).ordinary.Q) (h : B.Y.H) (t : L.J p B.Y B.π h)
    {M : Presentations.{u}} (r : M.Row V) (U : CoveringChart.Coordinates r)
    (A : Product B.Y h r),
    E.P.LocalDiagrams → E.P.DescentGerms E.R E.D → CoveringApplication.Principal E →
    FirstTensor r → CoveringApplication.Central.{u,v,z,s} B f h t.val r →
    U.Products → U.Decomposes → ExpansionData B h t U A →
    Nonempty (CoveringSpecialization.Model.{u,s,v} { A with D := CoveringGerm.form r }) →
      Covering B f h t.val r ∧ ∃ P : Product B.Y h r, P.Laws (fun x => B.rows h x t)

end Langlands.Stabilization.Descent
