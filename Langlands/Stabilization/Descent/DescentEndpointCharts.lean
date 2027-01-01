import Langlands.Stabilization.Descent.CoveringApplication
import Langlands.Stabilization.Descent.DescentEndpoint

/-! # The two covering charts with comparison at the selected row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentRefinement DescentIndividual DescentComparison
open DescentScalar Endoscopy.Weighted.OrbitalGerm Nonstandard
open scoped Classical

universe u v z s

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (E : Expansion.{u} F V)
variable {E} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
  (f : (E.S.input E.i).ordinary.Q)

/-- Keep the evidence at the same occurrence and row as both covering models. -/
def Charts (M : Presentations.{u}) (Q : ∀ h, L.J p B.Y B.π h → M.Row V → Prop) : Prop :=
  ∀ h (t : L.J p B.Y B.π h), ∃ (r : M.Row V) (U : CoveringChart.Coordinates r)
    (N : CoveringBranches.Terms U B.Y h),
    Q h t r ∧
    CoveringApplication.Central.{u,v,z,s} B f h t.val r ∧ U.Products ∧ U.Decomposes ∧
    N.Normalization (fun x => B.rows h x t) ∧ N.Realizes ∧ N.factors.Orbital ∧
    ∃ A : Product B.Y h r, A.pull = N.pull ∧
      Nonempty (CoveringSpecialization.Model.{u,s,v} { A with D := CoveringGerm.form r })

end DescentEndpoint

open DescentEndpoint

/-- Apply the covering comparisons with either the identity or an available
inductive comparison at each occurrence. -/
def DescentEndpointChartsStatement : Prop :=
  DescentEndpointStatement.{u,v,u,z,u} → NonstandardScalarIdentityStatement.{u} →
  NonstandardSubstitutionStatement.{u} → CoveringCentralizerStatement.{u,s} →
  CoveringChartStatement.{u} → CoveringGermStatement.{u} → Local.NonstandardGermStatement →
  CoveringSpecializationStatement.{u,s,0} → CoveringSpecializationStatement.{u,s,v} →
  CoveringStableStatement.{u,s} → DescentIdentityStatement.{u} →
  CoveringEndoscopicStatement.{0} → Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
    (f : (E.S.input E.i).ordinary.Q) (M : Presentations.{u})
    (Q : ∀ h, L.J p B.Y B.π h → M.Row V → Prop),
    E.P.LocalDiagrams → E.P.DescentGerms E.R E.D → CoveringApplication.Principal E →
    Charts.{u,v,z,s} B f M Q →
    (∀ h t r, Q h t r → Diagonal r.model ∨ ∃ n, M.Below n ∧ inductionBound r.T < n) →
      Rows B f M (fun r => r.second = r.first)

end Langlands.Stabilization.Descent
