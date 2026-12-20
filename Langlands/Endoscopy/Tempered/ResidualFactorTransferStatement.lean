import Langlands.Endoscopy.Tempered.ResidualTransferStatement
import Langlands.HarmonicAnalysis.Distribution.TensorProduct

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification HarmonicAnalysis Packet

universe u v w i g r o a t e

/-- The normalized full packet distribution at the identity of the component
group, before restricting its tests to the identity component. -/
def packetAtZero {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (R : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P) :
    Distribution (B.Y.group P.group).X :=
  (↑(B.C.kind P.group).index : ℂ)⁻¹ • ∑ j : R.Occ,
    R.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur)) •
      (B.Y.group P.group).theta (R.label j)

/-- The ordered product of the two identity components in the full product. -/
abbrev connectedPair (L R : LocalGroup.{g}) :=
  L.identity.toSubgroup.prod R.identity.toSubgroup

/-- Pass to the identity components in the given coordinates and extend by
zero to the full product. -/
def pairExtension (L R : LocalGroup.{g}) {Z : Type e} [Group Z] [TopologicalSpace Z]
    (δ : Z ≃ₜ* connectedPair L R) :
    SchwartzBruhat Z →ₗ[ℂ] SchwartzBruhat (L.X × R.X) :=
  (SchwartzBruhat.extendZero (U := (connectedPair L R : Set (L.X × R.X)))
    (L.identity.isOpen.prod R.identity.isOpen)).comp
      (Hecke.TestFunction.pullback δ.symm.toHomeomorph).toLinearMap

/-- A linear combination of supported ECR2 matches gives a single test
on the connected endoscopic product with the required spectral value.
The linear functionals on the full test spaces can be the orbital sums
at the chosen stable parameters. -/
def ResidualFactorTransferStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (allowed : ℕ → Prop) (x : Key K) (s : A (B.P x).I) (ε : (B.group x).X),
    let E := D.E x s
    let L := B.Y.group E.split.pos.param.group
    let R := B.Y.group E.split.neg.param.group
    let S := Distribution.tensor (packetAtZero B E.split.pos.param E.posPacket)
      (packetAtZero B E.split.neg.param E.negPacket)
    ∀ {Z : Type e} [Group Z] [TopologicalSpace Z] (δ : Z ≃ₜ* connectedPair L R)
      {Γ : Type t} (F : Γ → Distribution (B.group x).X)
      (G : Γ → Distribution (L.X × R.X)),
      (∀ φ : SchwartzBruhat (B.group x).X, B.S.Support (B.P x) s φ →
        ∀ h : SchwartzBruhat (L.X × R.X),
          E.transfer.matching _ _ _ E.xi φ h → ∀ γ, F γ φ = G γ h) →
      ∀ (f : SchwartzBruhat (residualGroup B x)) (z : ℂ),
        ResidualMatch B x D allowed s ε f z →
        ∃ h : SchwartzBruhat Z,
          (∀ γ, F γ (cosetTest (residualGroup B x) (B.group x).identity.isOpen ε f) =
            G γ (pairExtension L R δ h)) ∧ S (pairExtension L R δ h) = z

end Langlands.Endoscopy.Tempered
