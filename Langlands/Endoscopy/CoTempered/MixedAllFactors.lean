import Langlands.Endoscopy.CoTempered.MixedComparisonPair
import Langlands.Endoscopy.CoTempered.MixedComparisonAssemblyReduction

/-! # Comparing both factors at every component of a mixed pair -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR PacketTable MixedComparisonKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Parameter Parameter.LocalKind
open scoped Classical
universe u v w i g r o a l b d

namespace MixedAllFactors

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (J : B.Duality) {p : ℕ} [Fact p.Prime] {Q : PadicField.{b} p} (H : Q.TopologicalData)

/-- The signed virtual character identity on the connected tests of a key. -/
def VirtualAt (a : Key K) : Prop :=
  ∀ π (f : B.S.ConnectedTest (B.P a).group),
    J.virtual (B.P a) 0 π f.val = J.sign _ π * B.S.theta _ (J.dual _ π) f.val

/-- Either use the identity duality at degree zero, or compare the two keys by
principal transfer with the sign of a change of key. -/
def Input (a b : Key K) (β : ℂ) : Prop :=
  (a.G.degree = 0 ∧ a.G = b.G ∧ β = 1 ∧
    ∀ π, J.dual (B.P a).group π = π ∧ J.sign _ π = 1) ∨
  (β ^ 2 = 1 ∧ D.ECR1 a ∧ D.ECR1 b ∧
    (∀ t, ∃ f, (D.L a).matching (D.L a).principal f t) ∧
    ∃ X : KeyChange.{g,r,i,o,u,v,w,a,b,d} D H a b β,
      D.PrincipalAubert a J (D.L a).extendedTheta X.twisted)

/-- On a negative side one may also use a co-tempered row at that particular label. -/
def NegativeInput (R : InfinitesimalData.{u,v,w,l} B.C) (y x : Key K)
    (s : A (B.P y).I) (z : A (B.P x).I) (β : ℂ) : Prop :=
  Input.{u,v,w,i,g,r,o,a,b,d} D J H (D.choice y s).neg.key (D.choice x z).neg.key β ∨
    ∃ N : D.Negative R J y x s z, N.factor.beta = β

/-- Common component and character conditions for assembling the factor comparisons. -/
structure Conditions (y x : Key K) (move : A (B.P y).I ≃+ A (B.P x).I) : Prop where
  onto : ∀ G, Function.Surjective (J.dual G)
  square : ∀ π, J.sign (B.P y).group π ^ 2 = 1
  posSquare : ∀ s π, J.sign (D.E y s).split.pos.param.group π ^ 2 = 1
  negSquare : ∀ s π, J.sign (D.E y s).split.neg.param.group π ^ 2 = 1
  hG : (B.P x).group = (B.P y).group
  det : ∀ s, (B.P x).family.det (move s) = (B.P y).family.det s
  evenO : B.C.kind (B.P x).group = .evenO →
    B.S.ComponentTests (B.P x).group ∧
    ∃ (t : B.S.DetTwist (B.P y).group) (t' : B.S.DetTwist (B.P x).group),
      Nonempty (t.PacketAction (B.packet y)) ∧ Nonempty (t'.PacketAction (B.packet x)) ∧
      (∀ π, irrEquiv J onto hG.symm (t.twist π) = t'.twist (irrEquiv J onto hG.symm π)) ∧
      ∀ π, J.sign _ (t.twist π) = J.sign _ π
  decompose : ∀ s (f : B.S.Test (B.P x).group), B.S.Support (B.P x) (move s) f →
    ∃ (m : ℕ) (t : Fin m → B.S.Test (B.P x).group) (h : Fin m → (D.E x (move s)).Tests),
      (∀ π, B.S.theta (B.P x).group π f = ∑ j, B.S.theta (B.P x).group π (t j)) ∧
      ∀ j, B.S.Support (B.P x) (move s) (t j) ∧ (D.E x (move s)).Matches (t j) (h j)
  transport : ∀ s (f : B.S.Test (B.P x).group) (h : (D.E x (move s)).Tests),
    B.S.Support (B.P x) (move s) f → (D.E x (move s)).Matches f h →
      B.S.Support (B.P y) s (hG ▸ f) ∧
      ∃ h' : (D.E y s).Tests, (D.E y s).Matches (hG ▸ f) h' ∧ HEq h'.1 h.1 ∧ HEq h'.2 h.2
  endoscopic : ∀ s, D.EndoscopicAubert y J s
  ecr2 : D.ECR2 y
  virtual : ∀ s π f, B.S.Support (B.P y) s f →
    J.virtual (B.P y) s π f = J.sign _ π * B.S.theta _ (J.dual _ π) f
  pos : ∀ s, VirtualAt J (D.choice y s).pos.key
  neg : ∀ s, VirtualAt J (D.choice y s).neg.key

end MixedAllFactors

open MixedAllFactors

/-- Assemble the two signed comparisons at every label, with either sign of the
endoscopic decomposition allowed to carry the mixed member. -/
def MixedAllFactorsStatement : Prop :=
  MixedComparisonStatement.{u,v,w,i,g,r,o,a} →
  MixedFactorComparisonStatement.{u,v,w,i,g,r,o,a} →
  TransportMatchingStatement.{u,v,w,i,g,r,o,a,b,d} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (J : B.Duality) {p : ℕ} [Fact p.Prime] {Q : PadicField.{b} p} (H : Q.TopologicalData)
    (R : InfinitesimalData.{u,v,w,l} B.C) (y x : Key K)
    (move : A (B.P y).I ≃+ A (B.P x).I) (β γ : A (B.P y).I → ℂ),
    Conditions D J y x move →
    (∀ s, Input.{u,v,w,i,g,r,o,a,b,d} D J H (D.choice y s).pos.key
      (D.choice x (move s)).pos.key (β s)) →
    (∀ s, NegativeInput.{u,v,w,i,g,r,o,a,l,b,d} D J H R y x s (move s) (γ s)) →
    ∃ T : MixedPairing.Comparison D y x, T.move = move ∧
      (∀ π, HEq (T.dual π) (J.dual _ π)) ∧ T.sign = J.sign _ ∧
      (∀ s, (T.pos s).beta = β s) ∧ (∀ s, (T.neg s).beta = γ s)

end Langlands.Endoscopy.CoTempered
