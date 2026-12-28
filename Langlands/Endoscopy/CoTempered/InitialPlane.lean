import Langlands.Endoscopy.CoTempered.InitialTableLine
import Langlands.Endoscopy.CoTempered.StarInducedColumns
import Langlands.Endoscopy.Classification.BinaryPairing

/-! # Adjoining the first doubled line to the split degree-zero packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Langlands.Aubert.Twisted Packet InitialTableLine
universe t v k i g r o w u

/-- Compute the exceptional packet insertion from the common torus weight
and the comparison of the actual Levi induction with index-two induction. -/
def InitialPlaneStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {E : Type u} [Field E] [TopologicalSpace E] {D : TableJacquetData B E W}
    (T : JacquetTable B W) (Q : InitialTower.System D) (b : W) (x y : TableOcc B),
    x.key.G = Index.splitEven 0 → y.key.G = Index.splitEven 1 →
    y.param T.L = Multiset.replicate 2 (b,1) →
    (∀ j k, T.L.label y.key j = T.L.label y.key k → (B.P y.key).block j = (B.P y.key).block k) →
    B.PairingBijection x.key → B.PairingBijection y.key →
    D.InducedColumns (D.seg b 1) (Q.A b) →
    ∀ L, D.levi (B.P y.key).group (D.rank b) (B.P x.key).group = some L →
    let H := B.group y.key
    ∀ (d : IndexTwo H.identity.toSubgroup) (χ : H.identity.toSubgroup →* ℂˣ),
      IsOpen (χ.ker : Set H.identity.toSubgroup) → (∀ t, χ (d.conjugation t) = χ t) →
      (∀ k, H.ContainsLine ((B.packet y.key).label k) χ) →
      Nonempty ((L.induced (D.seg b 1) x.code.2).representation.Equiv (H.binaryInduced χ)) →
      Addition T Q b x y

end Langlands.Endoscopy.CoTempered
