import Langlands.Endoscopy.Classification.ProperSamples
import Langlands.Endoscopy.Classification.ProperCriterion

/-! # Reduction of proper transfer to finite simultaneous flip tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer OrderedCuts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    {s : A (B.P x).I}

/-- Principal contraction at any one positive presentation. -/
def PrincipalReduction (R : D.Operators) (x : Key K) : Prop :=
  ∃ (p : B.Presentation x) (hp : 0 < p.t)
    (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X)
    (_ : SecondCountableTopology (B.group (p.proper hp).residual).X)
    (_ : SecondCountableTopology (D.gl x).glGroup.X)
    (_ : SecondCountableTopology (D.gl (p.proper hp).residual).glGroup.X)
    (C : (p.proper hp).OriginChart R.linear (R.model p)), Nonempty (C.PrincipalRows D)

/-- A residual span at a chosen lift of the component class. The matching
relation on the left still uses the given representative. -/
def OrderedReduction (R : D.Operators) (x : Key K) (s : A (B.P x).I) : Prop :=
  ∃ (p : B.Presentation x) (hp : 0 < p.t) (t : A (B.P p.residual).I)
    (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X)
    (_ : SecondCountableTopology (B.group (p.proper hp).residual).X)
    (C : (p.proper hp).OriginChart R.linear (R.model p)),
    (B.P x).family.centralRelations.mkQ s = (B.P x).family.centralRelations.mkQ (pad p.keep t) ∧
      ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
        (C.fullResidual f,pair h) ∈ D.orderedSpan s t

/-- Cover all representatives admitting a single-pair removal. Only the
remaining ordered choices require overlap geometry. -/
structure ProperDescent (R : D.Operators) (x : Key K) : Prop where
  pairs : B.PairRemoval x
  presents : B.Presents x
  nontempered : ¬ x.G.Tempered x.ψ
  injective : Function.Injective B.C.dualConj
  principal : PrincipalReduction.{u,v,w,i,g,r,o,a} R x
  ordered : ∀ s, (∃ p : B.Presentation x, p.t = 1 ∧ p.Padded s) →
    OrderedReduction.{u,v,w,i,g,r,o,a} R x s
  geometry : ∀ s, B.SimpleSides x s → D.OverlapGeometry.{u,v,w,i,g,max g r,o,a,b,c,d} x s

/-- A finite sample for each ordered representative with simple sides. -/
def FlipSamples (R : D.Operators) (p : B.Presentation x) : Prop :=
  ∀ s, B.SimpleSides x s → ∃ C : FlipBasis.{u,v,w,i,g,r,o,a} R p s, C.Tests

section
variable (M : ProperModel.{u,v,w,i,g,r,o,a} R x Q)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (ind : ParabolicChart.InductionTraceStatement.{g,g,max g r,max g r})
    (lower : ∀ y : Key K, y.G.Smaller x.G → D.ECR1 y ∧ D.ECR2 y)
include M ord lower

include ind in
theorem PrincipalReduction.run (h : PrincipalReduction.{u,v,w,i,g,r,o,a} R x) :
    ECR.ECR1Statement Q (D.L x) := by
  obtain ⟨p,hp,_,_,_,_,_,_,C,⟨H⟩⟩ := h
  exact ProperModel.principal.{u,v,w,i,g,r,o,a} (p := p) (R := R) hp M (C := C) H ord ind
    (lower p.residual (p.proper hp).smaller).1

theorem OrderedReduction.run (h : OrderedReduction.{u,v,w,i,g,r,o,a} R x s) :
    ECR.ECR2Statement Q (D.E x s) := by
  obtain ⟨p,hp,t,_,_,_,_,C,e,H⟩ := h
  exact ProperModel.ordered.{u,v,w,i,g,r,o,a} (p := p) (R := R) hp M C ord (s := s) (t := t) e
    ((lower p.residual (p.proper hp).smaller).2 t) H

variable (T : ProperDescent.{u,v,w,i,g,r,o,a,b,c,d} R x)
include T

theorem ProperDescent.ordered_iff (hp : 0 < p.t) :
    (∀ s, ECR.ECR2Statement Q (D.E x s)) ↔ FlipSamples.{u,v,w,i,g,r,o,a} R p := by
  have eq (s : A (B.P x).I) (hs : B.SimpleSides x s) :=
    ProperModel.flip_iff.{u,v,w,i,g,r,o,a,b,c,d} (p := p) (R := R) M hp hs (T.geometry s hs)
      (fun y hy => (lower y hy).1)
  constructor
  · intro h s hs
    obtain ⟨C⟩ := FlipBasis.exists_basis.{u,v,w,i,g,r,o,a} R p s
    exact ⟨C,C.tests_iff.mpr ((eq s hs).mp (h s))⟩
  intro h s
  by_cases hs : B.SimpleSides x s
  · obtain ⟨C,hC⟩ := h s hs
    exact (eq s hs).mpr (C.tests_iff.mp hC)
  rw [SimpleSides.iff_no_single T.pairs T.presents T.nontempered T.injective] at hs
  push Not at hs
  exact OrderedReduction.run.{u,v,w,i,g,r,o,a} M ord lower (T.ordered s hs)

include ind in
theorem ProperDescent.transfer_iff (hp : 0 < p.t) :
    SectionTransfer.{u,v,w,i,g,r,o,a} R p ↔ FlipSamples.{u,v,w,i,g,r,o,a} R p := by
  rw [ProperModel.transfer_iff.{u,v,w,i,g,r,o,a} M hp,
    and_iff_right (PrincipalReduction.run.{u,v,w,i,g,r,o,a} M ord ind lower T.principal)]
  exact ProperDescent.ordered_iff.{u,v,w,i,g,r,o,a,b,c,d} M ord lower T hp

end
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
end

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet CoTempered CoTempered.PacketCoordinates CoTempered.OrderedSwap Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4500000
universe u t v k i g r o a l f b d z s m
namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{t} p}
    {L : LocalSystem.{t,v,k,i,t,max (t+1) r,o,a} (localWeilGroup F)}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param} {C D : Comparisons (localWeilGroup F)}

universe α β γ

private theorem lower_transfer
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
    (L.row.transfer K).ECR1 y ∧ (L.row.transfer K).ECR2 y := by
  obtain ⟨J,rfl,φ⟩ := y
  exact (smaller J hy φ).relations.1.2

/-- At a non-tempered key, reduce the proper packet problem to section levels
and one finite list of overlap pairs per representative with simple sides. -/
theorem proper_samples
    (ordered : MixedLeviOrderedStatement.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (rules : MixedLeviOrdered.Lemmas.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z})
    (reflection : MixedAllReflection.AllReflectionStatement.{t,v,k,i,t,max (t+1) r,o,a,s,m})
    (P : L.PureRange C G) (below : (L.row.componentClaims D).Below G)
    (smaller : ∀ J : Index (Quadratic (localWeilGroup F)), J.Smaller G → ∀ φ, L.WordPacket J φ)
    (I : Reflections.{t,v,k,i,t,max (t+1) r,o} (L.table G.extension))
    (strings : L.row.TowerStrings.{t,v,k,i,max (t+1) r,o,a} F G.extension)
    (T : (L.row.ops G.extension).ProperCharts.{t,v,k,i,t,max (t+1) r,o,a} (fun _ q =>
      (L.row.ops G.extension).ProperChart.{u,t,v,k,i,t,max (t+1) r,o,a,l,f,b,d,z,s,m} q) (G.key ψ))
    (descent : (L.row.ops G.extension).ProperDescent.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} (G.key ψ))
    (ord : SimultaneousTransfer.ParabolicChart.OrdinaryInductionTraceStatement.{t,max (t+1) r})
    (ind : SimultaneousTransfer.ParabolicChart.InductionTraceStatement.{t,t,max (t+1) r,max (t+1) r})
    {q : (L.table G.extension).Presentation (G.key ψ)} (hq : 0 < q.t) :
    let R := L.row.ops G.extension
    (∃ Q, R.ProperPacket.{t,v,k,i,t,max (t+1) r,o,a} (G.key ψ) (R.sectionValue q) Q) ↔
      R.SectionLevels.{t,v,k,i,t,max (t+1) r,o,a} q ∧ R.FlipSamples.{t,v,k,i,t,max (t+1) r,o,a} q := by
  have result := proper_criterion.{u,t,v,k,i,r,o,a,l,f,b,d,z,s,m} ordered rules reflection P below
    smaller I strings T hq
  refine result.2.trans (and_congr_right fun levels => ?_)
  obtain ⟨Q,M⟩ := result.1.mpr levels
  exact ProperDescent.transfer_iff.{t,v,k,i,t,max (t+1) r,o,a,α,β,γ} M ord ind
    (lower_transfer smaller) descent hq

end LocalSystem
end Langlands.Endoscopy.Classification
