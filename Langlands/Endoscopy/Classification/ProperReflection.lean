import Langlands.Endoscopy.Classification.ProperFlip
import Langlands.Endoscopy.Classification.ResidualGenerators

/-! # Comparing the simultaneous flip with two principal GL traces -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet Packet.BlockProjection HarmonicAnalysis SimultaneousTransfer
open CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I}

/-- Keep actual preimages for both principal transfers of a matched pair. -/
structure OverlapPair (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) where
  source : SchwartzBruhat (B.group x).X
  support : B.S.Support (B.P x) s source
  target : (D.E x s).Tests
  matched : (D.E x s).Matches source target
  pos : SchwartzBruhat (D.gl (D.choice x s).pos.key).glGroup.X
  neg : SchwartzBruhat (D.gl (D.choice x s).neg.key).glGroup.X
  left : (D.L (D.choice x s).pos.key).matching (D.L (D.choice x s).pos.key).principal pos
    ((D.choice x s).pos.atKey rfl target.1)
  right : (D.L (D.choice x s).neg.key).matching (D.L (D.choice x s).neg.key).principal neg
    ((D.choice x s).neg.atKey rfl target.2)

namespace OverlapPair
variable (z : D.OverlapPair x s)

def product : ℂ :=
  (D.L (D.choice x s).pos.key).extendedTheta z.pos *
  (D.L (D.choice x s).neg.key).extendedTheta z.neg

theorem value (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key) :
    z.product = (D.E x s).value z.target :=
  congrArg₂ (· * ·) ((D.stableAt _ (D.choice x s).pos.eq hp).ecr z.pos z.target.1 z.left)
    ((D.stableAt _ (D.choice x s).neg.eq hn).ecr z.neg z.target.2 z.right)

theorem exists_source {f : B.S.Test (B.P x).group} (hf : D.OverlapTest x s f) :
    ∃ z : D.OverlapPair x s, z.source = f := by
  obtain ⟨h,t,ht,⟨p,hp⟩,⟨n,hn⟩⟩ := hf
  exact ⟨⟨f,h,t,ht,p,n,hp,hn⟩,rfl⟩

end OverlapPair

/-- Geometry and generation used to extend a calculation on overlap pairs. -/
def OverlapGeometry (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) (s : A (B.P x).I) : Prop :=
  ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated

theorem OverlapGeometry.sum (G : D.OverlapGeometry.{u,v,w,i,g,r,o,a,b,c,d} x s)
    (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
    {F : Distribution (B.group x).X} (cmp : ∀ z : D.OverlapPair x s, z.product = F z.source)
    {f : B.S.Test (B.P x).group} (hf : B.S.Support (B.P x) s f)
    {n : ℕ} {h : Fin n → (D.E x s).Tests} (hm : MatchesSum (D.E x s) f h) :
    ∑ j, (D.E x s).value (h j) = F f := by
  obtain ⟨Y,A,geo,hk,hg⟩ := G
  refine hk.of_overlap geo hp hn A hg ?_ hf hm
  intro t ht
  obtain ⟨z,rfl⟩ := OverlapPair.exists_source ht
  exact ⟨z.target,z.matched,(z.value hp hn).symm.trans (cmp z)⟩

/-- A formula for a packet on supported tests turns its ordered identity into
an equality involving only the principal GL characters and the given formula. -/
theorem OverlapGeometry.iff (G : D.OverlapGeometry.{u,v,w,i,g,r,o,a,b,c,d} x s)
    (hp : D.ECR1 (D.choice x s).pos.key) (hn : D.ECR1 (D.choice x s).neg.key)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (F : Distribution (B.group x).X)
    (e : ∀ f, B.S.Support (B.P x) s f → B.S.distribution (B.P x) Q s f = F f) :
    ECR.ECR2Statement Q (D.E x s) ↔ ∀ z : D.OverlapPair x s, z.product = F z.source := by
  constructor
  · intro h z
    exact (z.value hp hn).trans ((h _ z.support _ z.matched).trans (e _ z.support))
  intro cmp f hf t ht
  have hm : MatchesSum (D.E x s) f (fun _ : Fin 1 => t) := by
    rw [MatchesSum,Fin.sum_univ_one]
    exact ht
  have hv := G.sum hp hn (F := F) cmp hf (n := 1) (h := fun _ => t) hm
  rw [Fin.sum_univ_one] at hv
  exact hv.trans (e f hf).symm

end

namespace Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}
    {s : A (B.P x).I}

/-- No upper packet or connected character occurs in this comparison. -/
def FlipTests (R : D.Operators) (p : B.Presentation x) (s : A (B.P x).I) : Prop :=
  ∀ z : D.OverlapPair x s, z.product = flipForm.{u,v,w,i,g,r,o,a} R p (project p.keep s) z.source

set_option maxHeartbeats 5200000 in
theorem ProperModel.flip_iff (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q) (hp : 0 < p.t)
    (hs : B.SimpleSides x s) (G : D.OverlapGeometry.{u,v,w,i,g,max g r,o,a,b,c,d} x s)
    (first : ∀ y : Key K, y.G.Smaller x.G → D.ECR1 y) :
    ECR.ECR2Statement Q (D.E x s) ↔ FlipTests.{u,v,w,i,g,r,o,a} R p s := by
  have ep := SimpleSides.smaller (B := B) (p := p) (x := x) (s := s) hs hp D
  have h₁ := first (D.choice x s).pos.key ep.1
  have h₂ := first (D.choice x s).neg.key ep.2
  have e := ProperModel.flip.{u,v,w,i,g,r,o,a} (B := B) (x := x) (D := D) (s := s)
    (p := p) (R := R) (Q := Q) M hp hs
  unfold FlipTests
  exact OverlapGeometry.iff.{u,v,w,i,g,max g r,o,a,b,c,d} (B := B) (D := D) (x := x) (s := s) G
    h₁ h₂ Q (flipForm.{u,v,w,i,g,r,o,a} R p (project p.keep s)) (fun f _ => e f)

end Operators
end Langlands.Endoscopy.Classification.PacketTable.Transfers
