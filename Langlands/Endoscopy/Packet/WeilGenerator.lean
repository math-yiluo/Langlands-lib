import Langlands.Endoscopy.Packet.GeneratorSign
import Langlands.Endoscopy.Packet.InfinitesimalPacket
import Langlands.Endoscopy.Parameter.WeilWeights

/-! # Generator signs for infinitesimal multisets given by Weil twists -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil Multiset
open scoped Classical
universe u r r' w

section
variable {α ι : Type*} [Fintype ι] {D : α → α} {a : ι → ℕ}
    (S : ∀ i, WeightString D (a i)) (ρ : ι → α)

/-- The indices of blocks with a given underlying Weil class, counting all lengths. -/
def blockFiber (b : α) : Finset ι := Finset.univ.filter fun j => ρ j = b

theorem middleMultiplicity_fiber (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i}) (b : α) :
    middleMultiplicity S b = ((blockFiber ρ b).filter fun i => ¬Even (a i)).card := by
  rw [middleMultiplicity, count_sum', blockFiber, Finset.filter_filter,
    ← Nat.cast_id (Finset.card _), Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : Even (a i)
  · simp [WeightString.middle, hi]
  · simp [hm i hi, hi, count_singleton, eq_comm (a := b)]

theorem middleMultiplicity_sign (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i}) (b : α)
    (he : Even ((blockFiber ρ b).filter fun i => Even (a i)).card) :
    (-1 : ℂ) ^ middleMultiplicity S b = (-1 : ℂ) ^ (blockFiber ρ b).card := by
  have h := Finset.card_filter_add_card_filter_not (s := blockFiber ρ b) (fun i => Even (a i))
  rw [middleMultiplicity_fiber S ρ hm, ← h, pow_add, he.neg_one_pow, one_mul]

end

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {t : ℕ}
    {d : Fin t → ℕ} (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    (hd : ∀ i, 0 < d i) (s : QuadraticWeilLift F E)
    (ρ : Fin t → IrreducibleBasis.{u,0} (weilSubgroup F E)) (hρ : ∀ i, s.conjugateDual (ρ i) = ρ i)
    (a : Fin t → ℕ) (h : ∀ i, infinitesimalClasses (Y i) =
      (s.weilWeightString (ρ i) (hρ i) (a i)).classes)
    {Irr : Type r} {Irr' : Type r'} (P : PairedPacket.{r,0,w} Irr (arthurFamily Y hd).Full)
    (dual : Irr → Irr')

include h in
theorem infinitesimalPacket_arthurElement (j : P.Occ) :
    (infinitesimalPacket Y hd s P dual).pairing j ((arthurFamily Y hd).centralRelations.mkQ
      (arthurElement a)) = P.pairing j ((arthurFamily Y hd).centralRelations.mkQ (arthurElement a)) := by
  change parityCharacter (overlapParity s.conjugateDual (fun i => infinitesimalClasses (Y i))
    (arthurElement a)) * _ = _
  rw [funext h, overlapParity_arthurElement (fun i => s.weilWeightString (ρ i) (hρ i) (a i))
    s.conjugateDual_involutive, AddChar.map_zero_eq_one, one_mul]
  rfl

include h in
theorem infinitesimalPacket_generator (i : Fin t) (j : P.Occ)
    (he : ¬Even (a i) → Even ((blockFiber ρ (ρ i)).filter fun k => Even (a k)).card) :
    (infinitesimalPacket Y hd s P dual).pairing j ((arthurFamily Y hd).centralRelations.mkQ (e i)) =
      (if Even (a i) then 1 else -(-1 : ℂ) ^ (blockFiber ρ (ρ i)).card) *
        P.pairing j ((arthurFamily Y hd).centralRelations.mkQ (e i)) := by
  change parityCharacter (overlapParity s.conjugateDual (fun k => infinitesimalClasses (Y k))
    (e i)) * _ = _
  apply congrArg (fun z : ℂ => z * P.pairing j ((arthurFamily Y hd).centralRelations.mkQ (e i)))
  let S := fun k => s.weilWeightString (ρ k) (hρ k) (a k)
  have hm : ∀ k, ¬Even (a k) → (S k).middle = {ρ k} := fun k =>
    s.weilWeightString_middle (ρ k) (hρ k) (a k)
  rw [funext h]
  split_ifs with hi
  · rw [overlapParity_e, WeightString.overlapWeight_even _ _ s.conjugateDual_involutive hi,
      AddChar.map_zero_eq_one]
  · rw [overlapParity_odd_sign S s.conjugateDual_involutive i (ρ i) (hρ i) (hm i hi),
      middleMultiplicity_sign S ρ hm _ (he hi)]

end Langlands.Endoscopy.Packet
