import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.CuspidalSupport.BlockMap

/-! # Block sizes under permutation inclusion of covered Levis -/

namespace Langlands.Geometric

open GeneralLinear (BlockShape)

variable {r : ℕ} (B C : BlockShape r) (w : Equiv.Perm (Fin r))

/-- The target block containing the image of the first coordinate in each source block. -/
abbrev permutedBlockIndex (i : Fin B.length) : Fin C.length :=
  CuspidalSupport.blockMap B C w i

/-- If the permutation maps each source block into a target block, the first coordinate
identifies the target block of every coordinate in that source block. -/
theorem blockIndex_permuted_index
    (h : ∀ a b, blockIndex B a = blockIndex B b → blockIndex C (w a) = blockIndex C (w b))
    (i : Fin B.length) (a : Fin (B.size i)) :
    blockIndex C (w (B.index i a)) = permutedBlockIndex B C w i :=
  h _ _ ((blockIndex_index B i a).trans (blockIndex_index B i _).symm)

/-- The size of a target block is the sum of the sizes of the source blocks mapped into it. -/
theorem size_eq_sum_of_permuted_blocks
    (h : ∀ a b, blockIndex B a = blockIndex B b → blockIndex C (w a) = blockIndex C (w b))
    (k : Fin C.length) :
    C.size k = ∑ i : Fin B.length, if permutedBlockIndex B C w i = k then B.size i else 0 := by
  have hcount : ∀ (i : Fin C.length) (a : Fin (C.size i)),
      blockIndex C (C.indexEquiv ⟨i, a⟩) = i := blockIndex_index C
  have hperm : ∀ (i : Fin B.length) (a : Fin (B.size i)),
      blockIndex C (w (B.indexEquiv ⟨i, a⟩)) = permutedBlockIndex B C w i :=
    blockIndex_permuted_index B C w h
  calc
    C.size k = ∑ a : Fin r, if blockIndex C a = k then (1 : ℕ) else 0 := by
      rw [← C.indexEquiv.sum_comp, Fintype.sum_sigma]
      simp only [hcount]
      simp [Finset.sum_ite_irrel]
    _ = ∑ i : Fin B.length, if permutedBlockIndex B C w i = k then B.size i else 0 := by
      rw [← Equiv.sum_comp w, ← B.indexEquiv.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hperm]
      split_ifs <;> simp

end Langlands.Geometric

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

/-- If conjugation by a permutation lift carries the source covered Levi into the target
covered Levi, a common divisor of the source block sizes divides every target block size. -/
theorem dvd_size_of_permutation_levi_inclusion {F : Type*} [Field F] {r n d : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (B C : BlockShape r) (w : Equiv.Perm (Fin r)) (g : σ.Extension)
    (hw : projection σ g = permutation r F w)
    (h : ∀ x : σ.Extension, g⁻¹ * x * g ∈ leviPreimage B σ → x ∈ leviPreimage C σ)
    (hd : ∀ i, d ∣ B.size i) (k : Fin C.length) : d ∣ C.size k := by
  have hblocks : ∀ a b, Geometric.blockIndex B a = Geometric.blockIndex B b →
      Geometric.blockIndex C (w a) = Geometric.blockIndex C (w b) := by
    intro a b hab
    by_cases he : w a = w b
    · rw [he]
    let y := kpTransvection (F := F) (w a) (w b) he
    obtain ⟨x, hx⟩ := projection_surjective σ y
    apply (kpTransvection_mem_leviSubgroup_iff (F := F) C (w a) (w b) he).mp
    have hproj : (permutation r F w)⁻¹ * y * permutation r F w ∈ B.leviSubgroup F := by
      rw [permutation_inv_mul_kpTransvection_mul]
      apply (kpTransvection_mem_leviSubgroup_iff (F := F) B _ _ _).mpr
      change Geometric.blockIndex B (w.symm (w a)) = Geometric.blockIndex B (w.symm (w b))
      simpa only [w.symm_apply_apply] using hab
    have hsource : g⁻¹ * x * g ∈ leviPreimage B σ := by
      change projection σ (g⁻¹ * x * g) ∈ B.leviSubgroup F
      rw [map_mul, map_mul, map_inv, hw, hx]
      exact hproj
    have htarget : projection σ x ∈ C.leviSubgroup F := h x hsource
    change y ∈ C.leviSubgroup F
    rwa [← hx]
  rw [Geometric.size_eq_sum_of_permuted_blocks B C w hblocks k]
  apply Finset.dvd_sum
  intro i _
  split_ifs
  · exact hd i
  · exact dvd_zero d

end Langlands.KazhdanPatterson
