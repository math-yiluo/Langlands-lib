import Langlands.Endoscopy.Classification.ProperContraction
import Langlands.Endoscopy.Classification.ProperPlacement
import Langlands.Endoscopy.Classification.ProperReduction

/-! # Ordered descent by a constant term on the side of a removed pair -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {s : A (B.P x).I} {δ : ZMod 2}

/-- Each inserted pair contributes zero to determinant parity. This also
works on the negative side without a condition on the central element. -/
theorem Presentation.Together.det (h : p.Together s δ) :
    (B.P x).family.det s = (B.P p.residual).family.det (project p.keep s) := by
  change (∑ j, s j * (B.C.dim ((B.P x).block j) : ZMod 2)) = _
  rw [← Equiv.sum_comp p.places,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [p.keeps,Fintype.sum_bool,h.at_pair,p.inserts,CharTwo.add_self_eq_zero,
    Finset.sum_const_zero,add_zero]
  rfl

theorem Presentation.Together.support_pad (h : p.Together s δ) (hp : 0 < p.t)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f) :
    B.S.Support (B.P x) (pad p.keep (project p.keep s)) f := by
  intro he
  have eq : pad p.keep (project p.keep s) ∈ (B.P x).family.plus ↔ s ∈ (B.P x).family.plus := by
    change (B.P x).family.det _ = 0 ↔ (B.P x).family.det _ = 0
    rw [h.det]
    exact iff_of_eq (congrArg (· = 0) ((p.proper hp).alignment.det (project p.keep s)))
  rw [eq]
  exact hf he

end

namespace Transfers
open OrderedCuts
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x y : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {s : A (B.P x).I} {t : A (B.P y).I}

/-- One factor changes by ordinary induction, while the other has the
same key. In both cases the order of the factors stays fixed. -/
inductive OrderedStep (D : B.Transfers.{u,v,w,i,g,max g r,o,a}) {x y : Key K}
    (s : A (B.P x).I) (t : A (B.P y).I) where
  | pos (A : FactorStep.{u,v,w,i,g,r,o} B (D.choice x s).pos.key (D.choice y t).pos.key)
      (e : (D.choice y t).neg.key = (D.choice x s).neg.key)
  | neg (e : (D.choice y t).pos.key = (D.choice x s).pos.key)
      (A : FactorStep.{u,v,w,i,g,r,o} B (D.choice x s).neg.key (D.choice y t).neg.key)

namespace OrderedStep
variable (S : OrderedStep.{u,v,w,i,g,r,o,a} D s t)

def side : ZMod 2 := match S with
  | .pos _ _ => 0
  | .neg _ _ => 1

def send (h : (D.E x s).Tests) : (D.E y t).Tests := match S with
  | .pos A e => ⟨Side.contract.{u,v,w,i,g,r,o} (D.choice x s).pos (D.choice y t).pos A h.1,
      Side.carry.{u,v,w,i,g,r,o} (D.choice x s).neg (D.choice y t).neg e h.2⟩
  | .neg e A => ⟨Side.carry.{u,v,w,i,g,r,o} (D.choice x s).pos (D.choice y t).pos e h.1,
      Side.contract.{u,v,w,i,g,r,o} (D.choice x s).neg (D.choice y t).neg A h.2⟩

theorem value (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (h : (D.E x s).Tests) : (D.E x s).value h = (D.E y t).value (S.send h) := by
  let H := D.choice x s
  let L := D.choice y t
  cases S with
  | pos A e =>
    exact congrArg₂ (· * ·) (Side.contract_value.{u,v,w,i,g,r,o} H.pos L.pos A ord h.1)
      (Side.carry_value.{u,v,w,i,g,r,o} H.neg L.neg e h.2)
  | neg e A =>
    exact congrArg₂ (· * ·) (Side.carry_value.{u,v,w,i,g,r,o} H.pos L.pos e h.1)
      (Side.contract_value.{u,v,w,i,g,r,o} H.neg L.neg A ord h.2)

end OrderedStep
namespace Operators

/-- The source and the changing factor use their own ordinary constant
terms. The required matching is for the fixed residual embedding. -/
def FactorDescent (R : D.Operators) (x : Key K) (s : A (B.P x).I) : Prop :=
  ∃ (p : B.Presentation x) (hp : 0 < p.t)
    (_ : NonarchimedeanGroup (B.group x).X) (_ : SecondCountableTopology (B.group x).X)
    (_ : ∀ j, SecondCountableTopology (R.linear.group (B.C.dim ((p.proper hp).gl j))).X)
    (_ : SecondCountableTopology (B.group (p.proper hp).residual).X)
    (C : (p.proper hp).OriginChart R.linear (R.model p))
    (S : OrderedStep.{u,v,w,i,g,r,o,a} D s (project p.keep s)),
    p.Together s S.side ∧ ∀ f, B.S.Support (B.P x) s f → ∀ h, (D.E x s).Matches f h →
      (D.E p.residual (project p.keep s)).Matches (C.fullResidual f) (S.send h)

theorem FactorDescent.ordered (H : FactorDescent.{u,v,w,i,g,r,o,a} R x s)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    OrderedReduction.{u,v,w,i,g,r,o,a} R x s := by
  obtain ⟨p,hp,n,m,g₀,r₀,C,S,hp',hm⟩ := H
  refine ⟨p,hp,project p.keep s,n,m,g₀,r₀,C,hp'.lift,?_⟩
  intro f hf h he
  exact orderedSpan.single (C.supported (s := project p.keep s) (hp'.support_pad hp hf))
    (hm f hf h he) (S.value ord h)

/-- It suffices to descend tests at representatives admitting an actual
one-sided pair. The descent itself can use a larger collection of pairs. -/
theorem ProperDescent.of_steps (pairs : B.PairRemoval x) (pres : B.Presents x)
    (ht : ¬ x.G.Tempered x.ψ) (hi : Function.Injective B.C.dualConj)
    (pr : PrincipalReduction.{u,v,w,i,g,r,o,a} R x)
    (steps : ∀ s, (∃ p : B.Presentation x, p.t = 1 ∧ ∃ δ, p.Together s δ) →
      FactorDescent.{u,v,w,i,g,r,o,a} R x s)
    (geo : ∀ s, B.SimpleSides x s → D.OverlapGeometry.{u,v,w,i,g,max g r,o,a,b,c,d} x s)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    ProperDescent.{u,v,w,i,g,r,o,a,b,c,d} R x := by
  refine ⟨pairs,pres,ht,hi,pr,?_,geo⟩
  rintro s ⟨p,hp,hs⟩
  obtain ⟨σ,he,δ,hd⟩ := hs.together hp
  exact FactorDescent.ordered.{u,v,w,i,g,r,o,a} (steps s ⟨p.movePlaces σ he,hp,δ,hd⟩) ord

end Operators
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
