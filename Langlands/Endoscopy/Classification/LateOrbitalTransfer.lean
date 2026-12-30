import Langlands.Endoscopy.Classification.LateOrdinaryComparison
import Langlands.Endoscopy.Classification.OrderedImage

/-! # Local orbital data for the transfer products in the ordinary comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Packet
universe u v w i g r o a

namespace PacketTable.Transfers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)

/-- Smooth transfer to the product and a generation criterion on the orbital
image, for a representative allowed on the identity component. -/
def OrbitalMatch (s : A (B.P x).I) : Prop :=
  ∃ Y : D.OrderedCuts x s, Y.Realizes ∧ Y.GridSpan ∧
    ∀ f : (B.group x).IdentityTest, ∃ k ∈ OrderedCuts.connectedProducts D x s,
      Y.groupOrbits.Matches f.val k

/-- Only representatives acting on the identity component are needed. -/
def OrbitalMatches : Prop :=
  ∀ s, (x.G.kind = .evenO → s ∈ (B.P x).family.plus) → D.OrbitalMatch x s

/-- The source itself is a sum of the source tests of pure matches. -/
def MatchedSum (s : A (B.P x).I) : Prop :=
  ∀ f : (B.group x).IdentityTest,
    ∃ (n : ℕ) (p : Fin n → (B.group x).IdentityTest) (q : Fin n → (D.E x s).Tests),
      (∀ j, (D.E x s).Matches (p j).val (q j)) ∧ f.val = ∑ j, (p j).val

end PacketTable.Transfers

/-- The ordered orbital hypotheses give the Arthur matching span and
simultaneous local transfer products at every global component. -/
def LateOrbitalTransferStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (x : Key K) (D : B.Transfers.{u,v,w,i,g,r,o,a}),
    (∀ s, (x.G.kind = .evenO → s ∈ (B.P x).family.plus) → D.OrbitalMatch x s →
      D.MatchedSum x s) ∧
    (D.OrbitalMatch x (B.P x).sArthur → D.ArthurSpan x) ∧
    ∀ (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a}),
      D.OrbitalMatches x → (∀ v, (U v).OrbitalMatches (Γ.aux v).key) →
      ∀ (f : (B.group x).IdentityTest) (t : Γ.Tests), ∃ T, Γ.TransferProduct D U 1 f t T

end Langlands.Endoscopy.Classification
