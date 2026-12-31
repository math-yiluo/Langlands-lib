import Langlands.Endoscopy.CoTempered.MixedPrincipalImage

/-! # The comparison at all components with projected principal tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR PacketTable MixedComparisonKeys
open Langlands.LocalFactor CommonClosure MixedPrincipalImage
open scoped Classical
universe u v w i g r o a l b d

namespace MixedImageFactors

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (J : B.Duality) {p : ℕ} [Fact p.Prime] {Q : PadicField.{b} p} (H : Q.TopologicalData)

/-- A single choice of component suffices for all tests at a given source. -/
def Projected (x : Key K) : Prop :=
  ∃ A : (B.group x).ComponentChoice, FixedCharacters (B := B) x A ∧ Reverse D x A

/-- The original alternatives include the degree-zero identity. The extra
alternative uses the same signed change of keys on the invariant image. -/
def Input (x y : Key K) (β : ℂ) : Prop :=
  MixedAllFactors.Input.{u,v,w,i,g,r,o,a,b,d} D J H x y β ∨
  (β ^ 2 = 1 ∧ D.ECR1 x ∧ D.ECR1 y ∧ Projected D x ∧
    ∃ X : KeyChange.{g,r,i,o,u,v,w,a,b,d} D H x y β,
      D.PrincipalAubert x J (D.L x).extendedTheta X.twisted)

/-- A negative comparison may instead come from a co-tempered row. -/
def NegativeInput (R : InfinitesimalData.{u,v,w,l} B.C) (y x : Key K)
    (s : A (B.P y).I) (z : A (B.P x).I) (β : ℂ) : Prop :=
  Input.{u,v,w,i,g,r,o,a,b,d} D J H (D.choice y s).neg.key (D.choice x z).neg.key β ∨
    ∃ N : D.Negative R J y x s z, N.factor.beta = β

/-- The scalar and the cut identity at any presentation of that scalar by a
change of key. The matching pair at the target is unrestricted. -/
def Signed {y x : Key K} {L M : Multiset B.C.Block} (s : B.Side y L) (t : B.Side x M)
    (β : ℂ) (R : MixedPairing.Factor (S := B.S) (s.eq ▸ B.packet s.key) (t.eq ▸ B.packet t.key)) :
    Prop :=
  R.beta = β ∧ ∀ X : KeyChange.{g,r,i,o,u,v,w,a,b,d} D H s.key t.key β, D.ECR1 t.key →
    MixedFactorSign.SignedIdentity D s.eq t.eq R X.Y.cuts

end MixedImageFactors

/-- Assemble the two factor families with the selected component map,
duality and signs, allowing projected transfer on either side at any label. -/
def MixedImageFactorsStatement : Prop :=
  MixedComparisonStatement.{u,v,w,i,g,r,o,a} →
  MixedPrincipalImage.FactorStatement.{u,v,w,i,g,r,o,a,b,d} →
  TransportMatchingStatement.{u,v,w,i,g,r,o,a,b,d} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (J : B.Duality) {p : ℕ} [Fact p.Prime] {Q : PadicField.{b} p} (H : Q.TopologicalData)
    (R : InfinitesimalData.{u,v,w,l} B.C) (y x : Key K)
    (move : A (B.P y).I ≃+ A (B.P x).I) (β γ : A (B.P y).I → ℂ),
    MixedAllFactors.Conditions D J y x move →
    (∀ s, MixedImageFactors.Input.{u,v,w,i,g,r,o,a,b,d} D J H (D.choice y s).pos.key
      (D.choice x (move s)).pos.key (β s)) →
    (∀ s, MixedImageFactors.NegativeInput.{u,v,w,i,g,r,o,a,l,b,d} D J H R y x s (move s)
      (γ s)) →
    ∃ T : MixedPairing.Comparison D y x, T.move = move ∧
      (∀ π, HEq (T.dual π) (J.dual _ π)) ∧ T.sign = J.sign _ ∧
      (∀ s, MixedImageFactors.Signed.{u,v,w,i,g,r,o,a,b,d} D H (D.choice y s).pos
        (D.choice x (T.move s)).pos (β s) (T.pos s)) ∧
      (∀ s, MixedImageFactors.Signed.{u,v,w,i,g,r,o,a,b,d} D H (D.choice y s).neg
        (D.choice x (T.move s)).neg (γ s) (T.neg s))

#check MixedImageFactorsStatement
end Langlands.Endoscopy.CoTempered
