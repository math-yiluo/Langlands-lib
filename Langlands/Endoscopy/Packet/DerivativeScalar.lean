import Langlands.Endoscopy.Packet.Branching

/-! # The scalar of a multiplicity-free total derivative -/

noncomputable section
namespace Langlands.Endoscopy.Packet.PairedPacket
open scoped Classical
variable {I J B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (L : PairedPacket I B) (M : PairedPacket J C) (D : I → J →₀ ℂ)

/-- Formal packet sum with its weights at a specified class. -/
def packetVector (c : C) : J →₀ ℂ :=
  ∑ j, M.pairing j c • Finsupp.single (M.label j) 1

theorem packetVector_label (hm : M.MultiplicityFree) (c : C) (j : M.Occ) :
    M.packetVector c (M.label j) = M.pairing j c := by
  rw [packetVector, Finsupp.finsetSum_apply, Fintype.sum_eq_single j]
  · simp
  · intro k hk
    have h : M.label k ≠ M.label j := fun e => hk (hm e)
    simp [h]

theorem packetVector_ne_zero (hm : M.MultiplicityFree) (c : C) (j : M.Occ) :
    M.packetVector c ≠ 0 := by
  have h := M.packetVector_label hm c j
  intro hz
  rw [hz, Finsupp.zero_apply] at h
  exact (AddChar.val_isUnit _ _).ne_zero h.symm

/-- The derivatives have natural multiplicities, their sum is multiplicity-free,
and the stable identity holds with scalar `ε`. -/
structure StableDerivative (ε : ℂ) : Prop where
  effective : ∀ i π, ∃ n : ℕ, D (L.label i) π = (n : ℂ)
  simple : ∀ π, (∑ i, D (L.label i)) π = 0 ∨ (∑ i, D (L.label i)) π = 1
  stable : ∑ i, D (L.label i) = ε • M.packetVector 0

namespace StableDerivative
variable {L M D} {ε : ℂ} (h : L.StableDerivative M D ε)
include h

theorem scalar (hm : M.MultiplicityFree) (j : M.Occ) : ε = 0 ∨ ε = 1 := by
  have he := h.simple (M.label j)
  simpa only [h.stable, Finsupp.smul_apply, M.packetVector_label hm,
    AddChar.map_zero_eq_one, smul_eq_mul, mul_one] using he

theorem vanish (hε : ε = 0) (i : L.Occ) : D (L.label i) = 0 := by
  ext π
  choose n hn using fun k => h.effective k π
  have hs := congrArg (fun v : J →₀ ℂ => v π) h.stable
  simp only [hε, zero_smul, Finsupp.zero_apply, Finsupp.finsetSum_apply, hn,
    ← Nat.cast_sum, Nat.cast_eq_zero] at hs
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Nat.zero_le (n k))).mp hs i
    (Finset.mem_univ _)
  rw [hn, hi, Nat.cast_zero, Finsupp.zero_apply]

/-- A single nonzero weighted sum rules out scalar zero. -/
theorem one_of_nonzero (hm : M.MultiplicityFree) (j : M.Occ) (b : B)
    (hn : ∑ i, L.pairing i b • D (L.label i) ≠ 0) : ε = 1 := by
  apply (h.scalar hm j).resolve_left
  intro hε
  exact hn (by simp [h.vanish hε])

theorem one_of_comparison (hm : M.MultiplicityFree) (j : M.Occ) (b : B) (c : C)
    {δ : ℂ} (hδ : δ ≠ 0)
    (hw : ∑ i, L.pairing i b • D (L.label i) = δ • M.packetVector c) : ε = 1 := by
  apply h.one_of_nonzero hm j b
  rw [hw]
  exact smul_ne_zero hδ (M.packetVector_ne_zero hm c j)

/-- The order-one case from the two possible signs on the twisted side. -/
theorem one_of_sign (hm : M.MultiplicityFree) (j : M.Occ) (hs : ε = 1 ∨ ε = -1) : ε = 1 := by
  apply (h.scalar hm j).resolve_left
  rcases hs with rfl | rfl <;> norm_num

end StableDerivative
end Langlands.Endoscopy.Packet.PairedPacket
