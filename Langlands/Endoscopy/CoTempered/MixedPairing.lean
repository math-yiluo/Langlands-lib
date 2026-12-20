import Langlands.Endoscopy.Classification.LocalPackets

/-! Comparing individual packet coefficients under Aubert duality in AGIKMS §4.4. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a
namespace MixedPairing

section
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
  {P Q : ECR.Parameter.{u,v,w,i} C}
  (L : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (M : Spectrum.PacketAt.{u,v,w,i,g,r,o} S Q)

/-- The signed image of an irreducible in the space of formal characters. -/
def image {I J : Type*} (dual : I ≃ J) (sign : I → ℂ) (π : I) : J →₀ ℂ :=
  Finsupp.single (dual π) (sign π)

/-- The transformed normalized character at the identity endoscopic element. -/
def transformed (dual : S.Irr P.group ≃ S.Irr Q.group) (sign : S.Irr P.group → ℂ)
    (f : S.ConnectedTest Q.group) : ℂ :=
  (↑(C.kind P.group).index : ℂ)⁻¹ *
    S.weightedValue L (image dual sign) (P.family.centralRelations.mkQ P.sArthur) f.val

/-- Comparison on one endoscopic factor, including its admissible twist. -/
structure Factor where
  dual : S.Irr P.group ≃ S.Irr Q.group
  sign : S.Irr P.group → ℂ
  sign_sq : ∀ π, sign π ^ 2 = 1
  beta : ℂ
  beta_sq : beta ^ 2 = 1
  compare : ∀ f, transformed (Q := Q) L dual sign f = beta * S.connectedValue Q M f
end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
  (x y : Key K)

/-- Signed commutation with endoscopic transfer. The target tests are decomposed into a
finite sum of tests with matching pure tensors, only on the allowed component. -/
structure Comparison where
  move : A (B.P x).I ≃+ A (B.P y).I
  det : ∀ s, (B.P y).family.det (move s) = (B.P x).family.det s
  kind : B.C.kind (B.P x).group = B.C.kind (B.P y).group
  dual : B.S.Irr (B.P x).group ≃ B.S.Irr (B.P y).group
  sign : B.S.Irr (B.P x).group → ℂ
  sign_sq : ∀ π, sign π ^ 2 = 1
  twists : B.C.kind (B.P y).group = .evenO →
    B.S.TwistComparison (B.packet x) (B.packet y) (image dual sign)
  pos : ∀ s, Factor (D.E x s).posPacket (D.E y (move s)).posPacket
  neg : ∀ s, Factor (D.E x s).negPacket (D.E y (move s)).negPacket
  commute : ∀ s f, B.S.Support (B.P y) (move s) f →
    ∃ (n : ℕ) (t : Fin n → B.S.Test (B.P y).group) (h : Fin n → (D.E y (move s)).Tests),
      (∀ π, B.S.theta (B.P y).group π f = ∑ j, B.S.theta (B.P y).group π (t j)) ∧
      (∀ j, B.S.Support (B.P y) (move s) (t j) ∧ (D.E y (move s)).Matches (t j) (h j)) ∧
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * B.S.weightedValue (B.packet x)
        (image dual sign) ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) f =
        ∑ j, transformed (Q := (D.E y (move s)).split.pos.param)
          (D.E x s).posPacket (pos s).dual (pos s).sign (h j).1 *
          transformed (Q := (D.E y (move s)).split.neg.param)
          (D.E x s).negPacket (neg s).dual (neg s).sign (h j).2

variable {D x y} (T : Comparison D x y)

/-- Product of the two factor signs at an endoscopic element. -/
def Comparison.beta (s : A (B.P x).I) : ℂ := (T.pos s).beta * (T.neg s).beta
end MixedPairing

/-- Packet comparison for the use of Lemma 4.4.4 in §7.6. Multiplicities are retained
throughout. The comparison of individual pairings is restricted to singleton fibers. -/
def MixedPairingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (x y : Key K) (T : MixedPairing.Comparison D x y),
    B.Paired x → B.Paired y → B.Independent y → D.ECR2 y →
    (∀ π, (B.packet y).multiplicity (T.dual π) = (B.packet x).multiplicity π) ∧
    ∀ (j : (B.packet x).Occ) (k : (B.packet y).Occ),
      (B.packet x).multiplicity ((B.packet x).label j) = 1 →
      (B.packet y).label k = T.dual ((B.packet x).label j) →
      T.beta 0 * B.sign y k (B.P y).sArthur =
        B.sign x j (B.P x).sArthur * T.sign ((B.packet x).label j) ∧
      ∀ s, B.sign y k (T.move s) / B.sign x j s = T.beta 0 / T.beta s

end Langlands.Endoscopy.CoTempered
