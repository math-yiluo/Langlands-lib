import Langlands.Endoscopy.Classification.AubertCharts
import Langlands.Endoscopy.SimultaneousTransfer.InductionTrace
import Langlands.Endoscopy.CoTempered.MixedChartedPrincipal

/-! # Principal Levi data at a mixed source -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable PrincipalCuts
open MeasureTheory HarmonicAnalysis TwistedAubert
open Aubert Aubert.General Aubert.ActualCutComplex BaseChange AubertFamily
open scoped Classical
universe u v w i g r o a b d

namespace MixedSourceLevis

section
variable {Q : Type u} (G : Index Q)

/-- Interchange the two orientations exactly where both occur. -/
def switch (s : Cuts G.degree) (c : Bool) : Bool :=
  if weyl G s = Finset.univ then !c else c

def mate (q : Label G) : Label G := (q.1, switch G q.1 q.2)

theorem switch_mem (s : Cuts G.degree) {c : Bool} (hc : c ∈ weyl G s) :
    switch G s c ∈ weyl G s := by
  unfold switch
  split
  · rename_i h
    rw [h]
    exact Finset.mem_univ _
  · exact hc

theorem mate_mem {q : Label G} (hq : q ∈ standard G) : mate G q ∈ standard G := by
  simp only [standard, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  exact ⟨hq.1, switch_mem G q.1 hq.2.1, hq.2.2⟩

/-- Write the projection as a cut independent of the Weyl label and a bit. -/
def base (s : Cuts G.degree) := (project G s false).1

def bit (s : Cuts G.degree) (c : Bool) := (project G s c).2

def label (s : Cuts G.degree) (c : Bool) : Label G := (base G s, bit G s c)

universe lev
abbrev Indices (s : Cuts G.degree) := ULift.{lev} ↥(weyl G s)

end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {y x : Key K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H)

/-- The diagonal block of the unsigned operator on Jacquet modules. -/
def jacquetOperator (s : Cuts x.G.degree) :
    Module.End ℂ ((Aubert.ActualCutComplex.shape s).JacquetModule (action H Y.X.A)) :=
  (coefficient H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m s).toLinearMap ∘ₗ
    LinearMap.proj (reflect s) ∘ₗ
    LinearMap.single ℂ (fun t : Cuts x.G.degree => (Aubert.ActualCutComplex.shape t).JacquetModule (action H Y.X.A)) s

/-- The actual block Levi and normalized constant term in the target coordinates. -/
structure CutLevi (s : Cuts x.G.degree) where
  M : LocalGroup.{b}
  e : letI := H.topology; M.X ≃ₜ* (Aubert.ActualCutComplex.shape s).Levi E.Carrier
  τ : MulAut M.X
  data : Descent (D.gl x).glGroup (D.gl x).twist M τ
  diagonal : ∀ m, data.chart.i m = Y.target ((Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (e m))
  radical : ∀ u, Y.target u ∈ data.chart.U ↔ u ∈ (Aubert.ActualCutComplex.shape s).unipotentSubgroup E.Carrier
  adm : IsAdmissible ((H.normalizedJacquet (Aubert.ActualCutComplex.shape s) (action H Y.X.A)).comp e.toMonoidHom)

variable {Y} {s : Cuts x.G.degree}

def CutLevi.jac (P : CutLevi Y s) : Distribution P.M.X :=
  twistedDistribution P.M.haar _ P.adm (jacquetOperator Y s)

section
variable (Z : D.OrderedCuts x 0) (e : Z.rows.Relabel (D.packetRows x 0))

abbrev Test (q : Label x.G) := SchwartzBruhat (Z.ordinaryChart e q).levi.X

def constant (q : Label x.G) (t : B.S.ConnectedTest (B.P x).group) : Test Z e q :=
  (Z.ambient.ordinaryConstant (B.acting_zero x) (Z.ambientIndex e q)).data.constant
    (restrict (B.group x) t.val)

/-- A finite virtual character of the full group need only realize the average
of the two orientations of an induced term on connected tests. -/
def Realizable : Prop :=
  ∀ q ∈ standard x.G, ∀ π : B.S.Irr (B.P x).group,
    ∃ v : B.S.Irr (B.P x).group →₀ ℂ, ∀ t : B.S.ConnectedTest (B.P x).group,
      B.S.realize _ v t.val =
        ((Z.ordinaryChart e q).term π (restrict (B.group x) t.val) +
          (Z.ordinaryChart e (mate x.G q)).term π (restrict (B.group x) t.val)) / 2

/-- Twisted Levi charts and rows over the ordered parabolics at component zero. -/
structure Charts (Y : GLTransport.{u,v,w,i,g,r,o,a,b,d} D y x H) where
  cut : ∀ s, reflect s = s → CutLevi Y s
  rows : Set (Row (D.gl x).glGroup (connected (B.group x)) (D.gl x).twist)
  levis : ∀ s hs c, Set (Row (cut s hs).M (Z.ordinaryChart e (label x.G s c)).levi (cut s hs).τ)

end

variable {Z : D.OrderedCuts x 0} {e : Z.rows.Relabel (D.packetRows x 0)}

namespace Charts
variable (A : Charts Z e Y)

def Presents : Prop :=
  ∀ f t, (D.L x).matching (D.L x).principal f t ↔
    ∀ R ∈ A.rows, R.Matches f (restrict (B.group x) t.val)

def MatchesConstants : Prop :=
  ∀ s hs f (t : B.S.ConnectedTest (B.P x).group),
    (∀ R ∈ A.rows, R.Matches f (restrict (B.group x) t.val)) →
    ∀ c ∈ weyl x.G s, ∀ R ∈ A.levis s hs c,
      R.Matches ((A.cut s hs).data.constant f) (constant Z e (label x.G s c) t)

/-- Topology, involutivity and compatibility of the positive parabolic root with
normalized block induction in the twisted chart. -/
structure TraceCharts : Prop where
  cutCountable : SecondCountableTopology (D.gl x).glGroup.X
  leviCountable : ∀ s hs, SecondCountableTopology (A.cut s hs).M.X
  involutive : Function.Involutive (D.gl x).twist
  cutRoot : ∀ s hs m, ((A.cut s hs).data.chart.root m : ℂ) =
    (H.leviHalfModulus (Aubert.ActualCutComplex.shape s) ((A.cut s hs).e m) : ℂˣ)

def CutTrace : Prop :=
  ∀ s hs f, Y.cutTerm s f = (A.cut s hs).jac ((A.cut s hs).data.constant f)

set_option maxHeartbeats 3000000 in
/-- Jacquet transfer on independently matched tests for the relevant Weyl labels. -/
def Jacquet : Prop :=
  ∀ s hs (v : B.S.Irr (B.P x).group →₀ ℂ),
    (∀ f t, (D.L x).matching (D.L x).principal f t →
      Y.inputTrace f = B.S.realize _ v t.val) →
    ∀ φ (ψ : ∀ w : Indices.{u,max g b} x.G s, Test Z e (label x.G s w.down.val)),
      (∀ w : Indices.{u,max g b} x.G s, ∀ R ∈ A.levis s hs w.down.val, R.Matches φ (ψ w)) →
      (A.cut s hs).jac φ =
        ∑ w : Indices.{u,max g b} x.G s, (Z.ordinaryChart e (label x.G s w.down.val)).jacSum v (ψ w)

end Charts
end MixedSourceLevis

open MixedSourceLevis MixedComparisonKeys

set_option maxHeartbeats 1800000 in
/-- Use the same ordered cuts and models as in ordinary transfer. The cut complex
is viewed in the source chart, without a temperedness hypothesis. -/
def MixedSourceLevisStatement : Prop :=
  PrincipalCuts.SignStatement.{u} → LocalGroup.InductionCharacterStatement.{g,r} →
  SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{g,b,max b d,max b d} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p} {H : E.TopologicalData}
    {x y : Key K} {β : ℂ} (X : KeyChange.{g,r,i,o,u,v,w,a,b,d} D H x y β)
    (J : B.Duality) (M : B.Models) (Z : D.OrderedCuts x 0)
    (e : Z.rows.Relabel (D.packetRows x 0))
    (A : Charts Z e (X.Y.atSource X.groupIndex)),
    J = B.duality M → M.Induction x 0 Z.ambient → Realizable Z e →
    A.Presents → A.MatchesConstants → A.TraceCharts → A.Jacquet →
    X.HasSourceLevis.{b,d,u,v,w,i,g,r,o,a,max g b} J

#check MixedSourceLevisStatement
end Langlands.Endoscopy.CoTempered
