import Langlands.Endoscopy.Classification.VisibleCopies

/-! # Stable comparison on the visible part of a Hecke class -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open GlobalPacket Packet Provisional
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3800000
universe u v w i g r o d b l α β h l' t' p' a b' c d' m n k j t e p q z s₀ c₁ c₂ m' n'

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    {X : B.Transfers.{u,v,w,i,g,r,o,a}} {A : Assembly T}
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})

/-- All isotypic parts of the transferred Hecke class, before imposing
any outside conditions. -/
abbrev Assembly.Spectrum (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β}) :=
  let ψ := M.embed.parameter D.blocks A.degree
  ↥(M.discrete.parts M.transfer.transfer.val (M.P.t ψ) (M.P.c ψ))

structure VisibleComparison where
  factors : PairFactors D.blocks
  signs : factors.Signs
  free : ∀ v, (T.aux v).packet.MultiplicityFree
  onto : ∀ v, Function.Surjective (T.aux v).packet.pairing
  U : AuxiliaryFamily.{h,l',t',p',i} (B.P x).family.Full
  V : VisibleCopies A (fun j : A.Spectrum M => M.discrete.mult j.val) U.Tuple
  reflection : x.G.kind = .evenO → (∀ k : D.blocks.Index, Even k.val.degree) →
    ∃ (v : T.V) (F : ((T.aux v).table.group (T.aux v).key).Reflection),
      Nonempty (V.Flip v F) ∧ T.EvenFactors v ∧ (T.aux v).table.EvenAction (T.aux v).key ∧
      Function.Injective (T.aux v).packet.pairing

namespace VisibleComparison
variable {M} (P : VisibleComparison.{u,v,w,i,g,r,o,d,b,l,α,β,h,l',t',p'} M)
    (R : JointExtensions T) (C : X.DiscreteSamples.{u,v,w,i,g,r,o,a,b',c,d'} x)

def copies : CopyProducts A where
  factors := P.factors
  signs := P.signs
  free := P.free
  onto := P.onto
  U := P.U
  H := P.V.family
  reflection := by
    intro he hd
    obtain ⟨v,F,⟨Q⟩,hv,ha,hi⟩ := P.reflection he hd
    exact ⟨v,F,⟨Q.lift⟩,hv,ha,hi⟩

def parts : P.copies.Parts (fun j : A.Spectrum M => M.discrete.mult j.val) where
  parent j := j.1.val
  copies j := P.V.count j.1.val j.2.val
  weight _ := rfl

def outside (j : A.Spectrum M) (t₀ : P.U.Tests) : ℂ :=
  ∑ u ∈ (P.V.count j).support, (P.V.count j u : ℂ) * P.U.trace u t₀

def localTrace (j : A.Spectrum M) (s : ∀ v, (A.globalization.jointGroup v).IdentityTest) : ℂ :=
  ∏ v, (A.globalization.jointGroup v).onIdentity.theta (P.V.factors j v)
    ((A.globalization.jointGroup v).inside (s v))

theorem sum (j : A.Spectrum M) (f : B.S.Test (B.P x).group) (t₀ : P.U.Tests) (w₀ : T.Tests) :
    (∑ k, @ite ℂ (j = P.parts.parent k) (Classical.propDecidable _)
      ((P.parts.copies k : ℂ) * P.copies.value R f t₀ w₀ k) 0) =
    P.outside j t₀ * P.localTrace j (R.average A f w₀) := by
  refine (P.V.sum j (fun i u => P.U.trace u t₀ * P.localTrace i (R.average A f w₀))).trans ?_
  unfold outside
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

/-- The test map varies with the auxiliary tests. Its scalar is independent
of the parent and of the input at every variable finite place. -/
structure FactorTests where
  test : P.U.Tests → (∀ v, (A.globalization.jointGroup v).IdentityTest) → M.X.D.space
  scale : P.U.Tests → ℂ
  nonzero : ∀ t₀, scale t₀ ≠ 0
  character : ∀ t₀ s (j : A.Spectrum M), M.discrete.character j.val (test t₀ s) =
    scale t₀ * componentFactor D.blocks x.G.kind * 2 ^ Fintype.card (Option T.V) *
      P.outside j t₀ * P.localTrace j s

namespace FactorTests
variable {P} (E : P.FactorTests)

theorem expands (f : B.S.Test (B.P x).group) (t₀ : P.U.Tests) (w₀ : T.Tests) :
    (P.parts.fibreRows R C).Expands f t₀ w₀ (E.scale t₀)
      (fun j => M.discrete.character j.val (E.test t₀ (R.average A f w₀))) := by
  apply P.parts.expands R C f t₀ w₀ _ _ P.V.present
  intro j
  rw [E.character, mul_assoc]
  exact congrArg (E.scale t₀ * componentFactor D.blocks x.G.kind *
    2 ^ Fintype.card (Option T.V) * ·) (P.sum R j f t₀ w₀).symm

variable (O : A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M P.signs)

/-- Match the same tensor to all individual stable terms of the Hecke
comparison, using the unshifted component convention. -/
def Matched : Prop :=
  ∀ f, (x.G.kind = .evenO → B.S.OnComponent 0 f) → ∀ t₀ w₀,
    A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M P.signs O.C'
      (E.test t₀ (R.average A f w₀))
      (fun y => E.scale t₀ * (P.copies.product R C).transferTerm f t₀ w₀ y)

variable {E R C O}

theorem connected (h : E.Matched R C O) : (P.copies.product R C).Connected := by
  intro f hf t₀ w₀
  exact (P.parts.fibreRows R C).connected (E.expands R C f t₀ w₀) (E.nonzero t₀)
    (O.evaluates _ _ (h f hf t₀ w₀)).2

/-- For even orthogonal groups with every block of even degree the
comparison now extends to all tests without a translated stable identity. -/
def ordinary (h : E.Matched R C O) (he : x.G.kind = .evenO)
    (even : ∀ j : D.blocks.Index, Even j.val.degree)
    (Z : Transfers.ZeroTraceRows.{u,v,w,i,g,r,o,a,m',n'} (C.cuts 0)) (hk : X.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → X.ECR1 y) : C.OrdinaryProducts T :=
  (P.copies.product R C).ordinary Z hk lower (P.copies.projected R C he even (connected h))

end FactorTests
end VisibleComparison
end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
