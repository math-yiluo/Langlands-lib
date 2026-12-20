import Langlands.Endoscopy.CoTempered.GoodPart
import Langlands.Endoscopy.Classification.LocalAubert
import Langlands.Endoscopy.Packet.Branching

/-! # Aubert transport across an induction by blocks of other types -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o l

/-- Read the multiplicities in a tempered induction and transport its
character restriction through the two assignments of Aubert packets. -/
def GoodPartAubertStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (R : InfinitesimalData.{u,v,w,l} B.C)
    (J : B.Duality) {x : Key K} (X : B.AubertRow R x), X.Assigned J →
    (B.PairingBijection X.swap.original → B.PairingBijection x) ∧
    ∀ {y : Key K} (Y : B.AubertRow R y), Y.Assigned J → DeletesBad B x y →
      B.TemperedSubset X.swap.original →
      ∀ (q : (B.P y).family.Full →+ (B.P x).family.Full)
        (I : B.S.Irr (B.P y).group → B.S.Irr (B.P x).group →₀ ℂ),
      (∀ j k, (B.P x).block j = (B.P y).block k →
        q ((B.P y).family.gen k) = (B.P x).family.gen j) →
      Y.swap.old.Branching X.swap.old q I →
      (∀ k j, ∃ n : ℕ, I (Y.swap.old.label k) (X.swap.old.label j) = n) →
      ∃ (f : X.swap.old.Occ ≃ (B.packet x).Occ) (g : Y.swap.old.Occ ≃ (B.packet y).Occ),
        (∀ j, (B.packet x).label (f j) = J.dual _ (X.swap.old.label j)) ∧
        (∀ k, (B.packet y).label (g k) = J.dual _ (Y.swap.old.label k)) ∧
        ∀ j, (∃! k, I (Y.swap.old.label k) (X.swap.old.label j) ≠ 0) ∧
          ∀ k, I (Y.swap.old.label k) (X.swap.old.label j) ≠ 0 →
            I (Y.swap.old.label k) (X.swap.old.label j) = 1 ∧
            SamePairing B x y (f j) (g k)

end Langlands.Endoscopy.CoTempered
