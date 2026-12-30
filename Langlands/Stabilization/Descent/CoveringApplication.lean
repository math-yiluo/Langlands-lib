import Langlands.Stabilization.Descent.CoveringBranches
import Langlands.Stabilization.Descent.CoveringCentralizer
import Langlands.Stabilization.Descent.DescentCorrection
import Langlands.Stabilization.Descent.ExpansionSupport

/-! # Both applications of stable covering in MW VII.5.8–9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentRefinement DescentIndividual DescentComparison
open DescentScalar Endoscopy.Weighted.OrbitalGerm Nonstandard
open scoped Classical

universe u v z s

namespace CoveringApplication

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  (E : Expansion.{u} F V)

/-- For a principal index the support does not come from a transfer. -/
def Principal : Prop :=
  ∀ h : {_a : Unit // (E.S.input E.i).X.QuasiSplitInner},
    ∀ y, E.eligible (.inr h) y →
    let D := E.D (E.child (.inr h)) y
    D.stableUnipotent ∈ geometricAt D.group.stable D.rows.near

variable {E} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
  (f : (E.S.input E.i).ordinary.Q) {M : Presentations.{u}}

/-- The scalar and component data with matching tests on the connected
centralizer in place of a comparison of distribution values. -/
def Central (h : B.Y.H) (t : L.Triple p) (r : M.Row V) : Prop :=
  let j := L.q t.1
  let q := t.2.val
  let D := E.D (E.child j) q.classOf
  let K := E.H (E.child j).val
  let g := transfer E j f
  let a := numbers E D.model.ambient.tau j
  Regular E D.model.ambient.tau j ∧ a.child = D.model.ambient.tau ∧
  Nonempty ((E.B j).central q.mu ≃ (B.Y.o h).weyl) ∧
  (∃ (vol : ℝ) (C : CoveringCentralizer.Model.{u,s} D r vol),
    vol ≠ 0 ∧ B.Y.C = a.constant vol ∧ r.model.W.input.IsStable r.model.W.unipotent ∧
    C.Matches ((E.S.input (E.child j).val).stable.classOf g)) ∧
  ∃ (I G : Type) (_ : Group I) (_ : Group G)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) I)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) G)
    (U : DescentInclusion (absoluteGaloisGroup F) I G) (C : DescentComponents U),
    Nonempty (DescentFixed.Diagram K q C) ∧
    Nonempty (DescentXi.Projection (A := E.S.input (E.child j).val) D.epsilon C.Q)

/-- A common triple for the two covering comparisons. The last product
only presents the pullback to the first chart for `Model`. No laws for
its factors or distributions are required. -/
def Charts (M : Presentations.{u}) : Prop :=
  ∀ h (t : L.J p B.Y B.π h), ∃ (r : M.Row V) (U : CoveringChart.Coordinates r)
    (N : CoveringBranches.Terms U B.Y h),
    inductionBound r.T < (E.S.input E.i).X.dimSC ∧
    Central.{u,v,z,s} B f h t.val r ∧ U.Products ∧ U.Decomposes ∧
    N.Normalization (fun x => B.rows h x t) ∧ N.Realizes ∧ N.factors.Orbital ∧
    ∃ A : Product B.Y h r, A.pull = N.pull ∧
      Nonempty (CoveringSpecialization.Model.{u,s,v} { A with D := CoveringGerm.form r })

end CoveringApplication

/-- Reduction of the local hypothesis of `DescentCorrection` to two
covering models and the regular orbital formulas. -/
def CoveringApplicationStatement : Prop :=
  CoveringCentralizerStatement.{u,s} → CoveringBranchesStatement.{u,v,u} →
  CoveringChartStatement.{u} → CoveringGermStatement.{u} → Local.NonstandardGermStatement →
  CoveringSpecializationStatement.{u,s,0} → CoveringSpecializationStatement.{u,s,v} →
  CoveringStableStatement.{u,s} → DescentIdentityStatement.{u} →
  CoveringEndoscopicStatement.{0} → Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {L : E.Torus} {p : Pair E.C} (B : Data.{u,v,u,z} L p)
    (f : (E.S.input E.i).ordinary.Q) (M : Presentations.{u}),
    E.P.LocalDiagrams → E.P.DescentGerms E.R E.D → CoveringApplication.Principal E →
    M.Below (E.S.input E.i).X.dimSC → CoveringApplication.Charts.{u,v,z,s} B f M →
      DescentCorrection.Local B f M

end Langlands.Stabilization.Descent
