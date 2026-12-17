import Langlands.Endoscopy.Generic.Connected
import Langlands.Endoscopy.ECR.ParabolicDescent

/-! # Connected ECR2 on finite sums of tensor products -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Packet ECR ECR.Parabolic

universe u v w i g r o j b a

section
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (R : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (I : Type j) [Fintype I]

/-- The connected occurrence labels, with the map on component groups and
the map from full occurrences to connected labels. -/
structure ConnectedLabels where
  B : Type b
  [group : AddCommGroup B]
  q : B →+ P.family.Full
  presents : PresentsConnected P q
  ρ : R.Occ → I
  η : I → AddChar B ℂ
  pairing : ∀ d x, R.pairing d (q x) = η (ρ d) x

attribute [instance] ConnectedLabels.group

variable {R I} (L : ConnectedLabels.{u,v,w,i,g,r,o,j,b} R I)

/-- Use the connected occurrence set itself as the label set. -/
def ConnectedLabels.packet : PairedPacket.{j,b,j} I L.B where
  Occ := I
  label := id
  pairing := L.η

/-- At each connected label the fiber trace agrees with the specified
connected character evaluation multiplied by the component index. -/
def ConnectedLabels.Reads (f : S.ConnectedTest P.group) (θ : I → ℂ) : Prop :=
  RestrictsAt R L.ρ f θ
end

/-- Character transfer from finite tensor expansions on the two factors
to the trace sum on the original connected packet. -/
def SplitTraceStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} (R : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P)
    {I : Type j} [Fintype I] (L : ConnectedLabels.{u,v,w,i,g,r,o,j,b} R I)
    (x : L.B) (s : A P.I), ConnectedSign P s → P.family.centralRelations.mkQ s = L.q x →
    ∀ (D : Endoscopic.{u,v,w,i,g,r,a,o,o} S P s)
      {J K : Type j} [Fintype J] [Fintype K]
      (H : ConnectedLabels.{u,v,w,i,g,r,o,j,b} D.posPacket J)
      (N : ConnectedLabels.{u,v,w,i,g,r,o,j,b} D.negPacket K),
      P.sArthur = 0 → D.split.pos.param.sArthur = 0 → D.split.neg.param.sArthur = 0 →
      ∀ (f : S.ConnectedTest P.group) (θ : I → ℂ), L.Reads f θ →
      ∀ {n : ℕ} (h : Fin n → D.Tests) (α : Fin n → J → ℂ) (β : Fin n → K → ℂ),
        (∀ m, H.Reads (h m).1 (α m)) → (∀ m, N.Reads (h m).2 (β m)) →
        TensorRelation R D n → MatchesSum D f.val h →
        ∑ y : J × K, ∑ m, α m y.1 * β m y.2 = ∑ i, L.η i x * θ i

end Langlands.Endoscopy.Generic
