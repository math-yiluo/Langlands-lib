import Langlands.Endoscopy.Classification.AuxiliaryProducts
import Langlands.Endoscopy.Classification.LocalIndex
import Langlands.Endoscopy.Classification.LateArthurShift

/-! # Local factors in point coordinates before the Arthur shift -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Packet
universe u v w i g r o a

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Matching on the actual point groups, including the factors at degree zero. -/
def Transfers.PointMatched (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (d : (B.group x).IdentityTest → ℂ) : Prop :=
  let T := D.E x (B.P x).sArthur
  ∀ f : (B.group x).IdentityTest, ∃ (n : ℕ) (c : Fin n → ℂ)
      (p : Fin n → (B.group x).IdentityTest) (q : Fin n → T.Tests),
    (∀ l, T.Matches (p l).val (q l)) ∧
    (∀ π : (B.group x).Irr.{g,r}, (B.group x).theta π f.val =
      ∑ l, c l * (B.group x).theta π (p l).val) ∧
    d f = ∑ l, c l * B.pointProduct T (q l)

namespace Globalization
variable (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

abbrev SignsAtPlaces := ∀ v, A ((Γ.aux v).table.P (Γ.aux v).key).I

/-- A choice of representatives for an unshifted component, compatible with
identity tests in the even orthogonal case. -/
def Lifts (z : Γ.Cmp) (b : Γ.SignsAtPlaces) : Prop := ∀ v,
  let P := (Γ.aux v).table.P (Γ.aux v).key
  P.family.centralRelations.mkQ (b v) = (Γ.aux v).localization.full z.val ∧
    ((Γ.aux v).key.G.kind = .evenO → b v ∈ P.family.plus)

/-- Product of the local packet values before changing the global variable. -/
def pointTerms (b : Γ.SignsAtPlaces) (t : Γ.Tests) : ℂ :=
  ∏ v, (Γ.aux v).table.pointDistribution ((Γ.aux v).table.P (Γ.aux v).key)
    (Γ.aux v).packet (b v) (t v).val

end Globalization
end PacketTable

/-- Convert matching at the distinguished place and compute the product at
all auxiliary places on the same component variable. -/
def PointPacketFactorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x), 0 < x.G.degree →
    (B.TrivialEndpoint → ∀ (D : B.Transfers.{u,v,w,i,g,r,o,a}) (Z : Γ.Factors),
      D.PointMatched x (Z.distinguished 0) ↔ (Γ.fibre (D := D.row) (Γ.packetSlice Z)).Matched) ∧
    (∀ z, ∃ b, Γ.Lifts z b) ∧
    ∀ z b, Γ.Lifts z b → ∀ t : Γ.Tests,
      (∀ v, (Γ.aux v).table.S.Support ((Γ.aux v).table.P (Γ.aux v).key) (b v) (t v).val) ∧
      Γ.pointTerms b t = Γ.packetProduct (Late.arthur Γ.blocks x.G.kind + z) t

end Langlands.Endoscopy.Classification
