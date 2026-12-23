import Langlands.Endoscopy.Classification.AubertBaseField
import Langlands.Endoscopy.Classification.AubertPresentation
import Langlands.Endoscopy.Classification.LocalPrincipalTrace
import Langlands.Endoscopy.Classification.LocalPrincipalInduction
import Langlands.Endoscopy.Classification.LocalPrincipalReduction

/-! # Principal comparison with restriction and deformation over a common field -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open PrincipalCuts TwistedAubert Aubert.General
universe u v w i g r o a b d l k
namespace PacketTable.GLComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)
    (F : Type b) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Use the ordinary charts from the ordered zero label with Levi restrictions over `F`. -/
def sharedRowsOver (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))
    (cut : ∀ s, reflect s = s → Y.CutLevi s) (rows : D.PrincipalRows x) :
    Y.PrincipalExtension Z e where
  cut := cut
  rows := rows
  levis := (Y.ofRowsOver F (Z.ordinaryChart e)
    (fun q => Z.ambient.ordinaryConstant (B.acting_zero x) (Z.ambientIndex e q)) cut rows).levis

/-- The elementary descent and trace results used for the principal comparison.
The parameter field of the incidence and restriction statements can differ from `E.Carrier`. -/
structure BaseSteps : Prop where
  incidence : ∀ A : Y.PrincipalData, Function.Involutive (D.gl x).twist →
    SecondCountableTopology (connected (B.group x)).X → Replete A.rows → A.ChambersOver F →
      (Y.ofRowsOver F A.ordinary A.descent A.cut A.rows).CosetDescent
  lifts : ∀ {G H : LocalGroup.{g}} {M : LocalGroup.{b}} {N : LocalGroup.{g}}
    {θ : MulAut G.X} {τ : MulAut M.X} {P : Descent G θ M τ} {Q : Descent H 1 N 1}
    {R : Row M N τ} {S : Row G H θ} {rows : Set (Row G H θ)},
    R.Restricts F P Q S → S ∈ rows → R.Lifts P Q rows
  charts : ∀ A : Y.PrincipalData, [SecondCountableTopology (connected (B.group x)).X] →
    Function.Involutive (D.gl x).twist →
    (∀ q ∈ standard x.G, letI := (A.ordinary q).na
      IsUnimodularModulus (A.ordinary q).U (A.ordinary q).closed) → A.TraceCharts
  cosets : PrincipalCosetsStatement.{u,v,w,i,g,r,o,a,b,d}
  deep : DeepLiftsStatement.{u,v,w,i,g,r,o,a,b,d}
  jacquet : JacquetStatement.{u,v,w,i,g,r,o,a,b,d}
  descent : PrincipalDescentStatement.{u,v,w,i,g,r,o,a,b,d}
  trace : PrincipalTraceStatement.{u,v,w,i,g,r,o,a,b,d}
  induction : InductionStatement.{u,v,w,i,g,r,o,a,b,d}
  reduction : LocalSystem.PrincipalReductionStatement.{u,v,w,i,g,r,o,a,b,d,l}

end PacketTable.GLComparison

open PacketTable

/-- Apply the two kinds of descent to the same restricted rows and use the
normalized signed sums, then change packet keys on the rational matching tests. -/
theorem LocalSystem.principal_of_base
    {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    {K : Option (Quadratic W)} {n : ℕ} (U : (L.table K).AubertFamily.{u,v,w,i,g,r,o,l} n)
    (x : Key K) (h : x.G.degree ≤ n) (c : x.G.CoTempered x.ψ)
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} (L.transfer K) (U.source x h c).swap H)
    (steps : GLComparison.BaseSteps.{u,v,w,i,g,r,o,a,b,d,l} Y F)
    (hθ : Function.Involutive Y.X.θ)
    (M : (L.table K).Models) (he : U.J = (L.table K).duality M)
    (Z : (L.transfer K).OrderedCuts x 0) (e : Z.rows.Relabel ((L.transfer K).packetRows x 0))
    (hmodel : M.Induction x 0 Z.ambient)
    (cut : ∀ s, reflect s = s → Y.CutLevi s) (rows : (L.transfer K).PrincipalRows x)
    (hr : GLComparison.RationalPresentation.{u,v,w,i,g,r,o,a,b,d,k} Y rows)
    (hc : (Y.sharedRowsOver F Z e cut rows).data.ChambersOver F)
    (h1 : (L.transfer K).ECR1 (U.source x h c).swap.original) :
    U.Principal (L.transfer K) x h c Y.cuts := by
  let := H.topology
  let := Z.connected_secondCountable e
  have ht : Function.Involutive ((L.transfer K).gl x).twist := by
    intro y
    obtain ⟨g, rfl⟩ := Y.target.surjective y
    rw [← Y.newTwist, ← Y.newTwist, hθ g]
  let A := Y.sharedRowsOver F Z e cut rows
  obtain ⟨hpres, hrep, hkeys⟩ := hr.spec
  have hcos : A.data.CosetDescent := steps.incidence A.data ht inferInstance hrep hc
  have hrow : A.data.RowDescent := by
    intro s hs t _ R hR
    obtain ⟨S,hS,hres⟩ := hR
    exact steps.lifts hres hS
  have hJ := steps.jacquet Y A.data (steps.deep Y A.data hpres (steps.cosets Y A.data hcos))
  obtain ⟨ho, hg⟩ := steps.trace A.data (steps.charts A.data ht (fun q _ => A.unimodular q))
  have hI := steps.induction Y A.data hpres (steps.descent A.data hrow) ho hg
  exact U.principal_of_aubert (L.transfer K) x h c Y.transport.inputTrace Y.cuts
    (steps.reduction L U x h c Y A.data (A.normalized M he hmodel) hJ hI) hkeys h1 (L.presents K _)

end Langlands.Endoscopy.Classification
