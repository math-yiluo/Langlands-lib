import Langlands.Endoscopy.Tempered.PacketReturnStatement

/-! # Recovering the full tempered identities from a proper presentation -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- The second copy of each inserted good block has zero coordinate. -/
def ZeroOnSecond (q : B.Presentation x) (s : A (B.P x).I) : Prop :=
  ∀ j, s (q.places (.inr (j, true))) = 0

/-- The packet obtained by equipping the given occurrences with the
characters of the distinguished induction. -/
def marked (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (ℓ : (B.packet x).Occ → AddChar (B.P x).family.Full ℂ) :
    ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := (B.packet x).Occ
  label := (B.packet x).label
  pairing := ℓ

/-- Assignment of the induced packet up to renumbering. -/
def Assigned {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} (R : D.Operators)
    (q : B.Presentation x) (N : q.Counts) : Prop :=
  ∀ ℓ, Labels R q N ℓ →
    (marked B x ℓ).Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

/-- Transfer between the two ordered endoscopic data at representatives
differing by the central vector, only in the direction needed for missing
words. Neither the source packet distribution nor its operators occur here. -/
def CentralMatches (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)
    (q : B.Presentation x) : Prop :=
  ∀ s, ¬ZeroOnSecond q s → ∀ f, B.S.Support (B.P x) s f →
    ∀ h, (D.E x s).Matches f h →
      ∃ k, (D.E x (s + z _)).Matches f k ∧ (D.E x (s + z _)).value k = (D.E x s).value h

end InducedLabels

open InducedLabels

/-- In a proper presentation with at most one inserted good pair, testing
only the words of trivial permutation suffices, given central transport
of the endoscopic tests and assignment of the induced packet. -/
def SinglePairStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (A : Presentations R q),
    B.Presents x → x.G.Tempered x.ψ → 0 < q.t →
    Subsingleton {j // B.C.goodType (B.P x).group (q.gl j)} →
    (B.packet q.residual).MultiplicityFree → (A.counts q).Disjoint →
    Assigned R q (A.counts q) →
    (B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0) →
    CentralMatches D q →
    (∀ u : q.Word, u.perm = 1 → Supported R q u) →
      B.Paired x ∧ (B.packet x).MultiplicityFree ∧ R.Realizes q (A.counts q) ∧
        D.ECR2 x ∧ R.ALIR x

end Langlands.Endoscopy.Tempered
