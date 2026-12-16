import Langlands.Endoscopy.Packet.WeilGenerator
import Langlands.Endoscopy.Parameter.PairOverlap

/-! # Counting conjugate-dual pairs by the base of each weight string -/

noncomputable section
namespace Langlands.Endoscopy
open scoped Classical
open Multiset Parameter.DualPairs
variable {α ι : Type*} {D : α → α}

theorem Parameter.DualPairs.pairCount_fixed (M : Multiset α) (T : Finset α)
    (hD : Function.Involutive D) (hs : ∀ b ∈ M, b ∈ T) (hf : ∀ b ∈ T, D b = b) :
    pairCount D M = ∑ b ∈ T, M.count b / 2 := by
  have hM : M.map D = M := (Multiset.map_congr (g := id) rfl
    (fun b hb => hf b (hs b hb))).trans (Multiset.map_id _)
  obtain ⟨L,S,h⟩ := exists_labeling D M hD hM
  have hl : ∀ b ∈ L, b ∈ T := by
    intro b hb
    apply hs
    rw [h.1]
    exact mem_add.mpr (.inl (mem_add.mpr (.inl hb)))
  rw [h.pairCount_eq hD, ← sum_count_eq_card hl]
  apply Finset.sum_congr rfl
  intro b hb
  have he : (L.map D).count b = L.count b := by
    simpa only [hf b hb] using count_map_eq_count' D L hD.injective b
  rw [h.1, count_add, count_add, he]
  have := nodup_iff_count_le_one.mp h.2.1 b
  omega

namespace Packet

theorem WeightString.card_lower {d : ℕ} (S : WeightString D d) : S.lower.card = d / 2 := by
  have hc : S.classes.card = d := by simp [classes, Multiset.card_sum]
  rw [S.classes_eq, card_add, card_add, card_map] at hc
  by_cases hd : Even d
  · rw [middle, dite_eq_left hd, card_zero] at hc
    omega
  · rw [middle, dite_eq_right hd, card_singleton] at hc
    omega

variable [Fintype ι] {a : ι → ℕ} (S : ∀ i, WeightString D (a i))

theorem pairCount_classes (hD : Function.Involutive D) :
    pairCount D (∑ i, (S i).classes) = (∑ i, a i / 2) + pairCount D (∑ i, (S i).middle) := by
  have hm : (∑ i, (S i).middle).map D = ∑ i, (S i).middle := by
    change mapAddMonoidHom D _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [(S i).middle_eq, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j.rev = j <;> simp [hj, (S i).reverse]
  have he : (∑ i, (S i).lower.map D) = (∑ i, (S i).lower).map D :=
    (map_sum (mapAddMonoidHom D) (fun i => (S i).lower) _).symm
  simp only [WeightString.classes_eq, Finset.sum_add_distrib, he, pairCount_add hD hm,
    Multiset.card_sum, WeightString.card_lower]

/-- Half-lengths and the pairs of odd middle positions at a single base class. -/
def fiberPairs (a : ι → ℕ) (ρ : ι → α) (b : α) : ℕ :=
  (∑ i ∈ blockFiber ρ b, a i / 2) + ((blockFiber ρ b).filter fun i => ¬Even (a i)).card / 2

theorem pairCount_fibers (ρ : ι → α) (hD : Function.Involutive D) (hf : ∀ i, D (ρ i) = ρ i)
    (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i}) :
    pairCount D (∑ i, (S i).classes) = ∑ b ∈ Finset.univ.image ρ, fiberPairs a ρ b := by
  have ht (i : ι) (_ : i ∈ Finset.univ) : ρ i ∈ Finset.univ.image ρ := Finset.mem_image_of_mem ρ (by simp)
  have hs : ∀ b ∈ ∑ i, (S i).middle, b ∈ Finset.univ.image ρ := by
    intro b hb
    obtain ⟨i,hi,he⟩ := mem_sum.mp hb
    by_cases ha : Even (a i)
    · simp [WeightString.middle, ha] at he
    · rw [hm i ha, mem_singleton] at he
      exact he.symm ▸ ht i hi
  have hu : ∀ b ∈ Finset.univ.image ρ, D b = b := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact hf i
  rw [pairCount_classes S hD, pairCount_fixed _ _ hD hs hu,
    ← Finset.sum_fiberwise_of_maps_to ht (fun i => a i / 2), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun k => (∑ i ∈ blockFiber ρ b, a i / 2) + k / 2) (middleMultiplicity_fiber S ρ hm b)

end Packet
end Langlands.Endoscopy
