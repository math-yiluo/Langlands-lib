import Langlands.Endoscopy.ECR.StableSubspace
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # Recovering a stable derivative from comparisons with one negative copy -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank Finsupp
open scoped Classical
universe u i j v w o r

/-- One sign comparison for each split having exactly one negative copy
suffices, together with the packet bound and a stable equality up to scalar. -/
def StarSplitDerivativeStatement : Prop :=
  ∀ {U : Type u} {I : Type i} {J : Type j} {ι : Type v} {κ : Type w}
    [Fintype ι] [Fintype κ] {P : GoodFamily ι} {Q : GoodFamily κ}
    (L : PairedPacket.{i,v,o} I P.Full) (M : PairedPacket.{j,w,r} J Q.Full)
    (s : I ↪ U) (t : J ↪ U) (F : Module.End ℕ (U →₀ ℕ)) (copies : Finset ι) (ε : ℂ),
    copies.Nonempty → Function.Injective L.pairing → M.MultiplicityFree → M.Occ →
    let k := copies.card
    let D := coeff F k s t
    (∀ q : U, ∑ a, (F^k) (single (s (L.label a)) 1) q ≤ k.factorial) →
    (∑ a, D (L.label a)) = ε • M.packetVector 0 →
    (∀ x : A ι, (copies.filter fun m => x m ≠ 0).card = 1 → ∃ y : Q.Full,
      ∑ a, L.pairing a (P.centralRelations.mkQ x) • D (L.label a) = M.packetVector y) →
    ε = 1 ∧ L.StableDerivative M D 1

end Langlands.Endoscopy.CoTempered
