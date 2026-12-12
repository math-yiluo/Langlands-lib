import Langlands.GroupScheme.Dynamic.GeneralLinear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Matrix.Basis

/-! # Matrix normalizers for conjugate block parabolics -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.GroupScheme.GeneralLinear

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem mul_single_one_mul_entry (A B : Matrix I I ℂ) (i j k l : I) :
    (A * Matrix.single k l (1 : ℂ) * B) i j = A i k * B l j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single l]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro l' _ hne
    rw [Matrix.mul_single_apply_of_ne (1 : ℂ) k l i l' hne, zero_mul]
  · simp

private theorem exists_permutation_nonzero_entries (g : (Matrix I I ℂ)ˣ) :
    ∃ p : Equiv.Perm I, ∀ i, (g : Matrix I I ℂ) (p i) i ≠ 0 := by
  have hunit := Matrix.isUnit_det_of_left_inverse
    (show (↑(g⁻¹) : Matrix I I ℂ) * (g : Matrix I I ℂ) = 1 from g.inv_val)
  have hd := hunit.ne_zero
  rw [Matrix.det_apply] at hd
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  refine ⟨p, fun i hi => hp ?_⟩
  rw [Finset.prod_eq_zero (f := fun j => (g : Matrix I I ℂ) (p j) j) (Finset.mem_univ i) hi, smul_zero]

set_option maxHeartbeats 2600000 in
private theorem blockTriangular_of_normalizes (e : I → ℤ) (g : (Matrix I I ℂ)ˣ)
    (hg : ∀ M : Matrix I I ℂ, M.BlockTriangular (OrderDual.toDual ∘ e) →
      ((↑(g⁻¹) : Matrix I I ℂ) * M * (g : Matrix I I ℂ)).BlockTriangular (OrderDual.toDual ∘ e)) :
    (g : Matrix I I ℂ).BlockTriangular (OrderDual.toDual ∘ e) := by
  intro i j hij
  change e i < e j at hij
  by_contra hne
  obtain ⟨p, hp⟩ := exists_permutation_nonzero_entries g⁻¹
  let A := Finset.univ.filter fun k : I => e i ≤ e k
  let B := Finset.univ.filter fun k : I => e j ≤ e k
  have hToB (k : A) : p k ∈ B := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    apply le_of_not_gt
    intro hk
    have hki : e i ≤ e k := (Finset.mem_filter.mp k.2).2
    have hzero := hg (Matrix.single (k : I) i (1 : ℂ)) (Matrix.blockTriangular_single' hki (1 : ℂ))
      (i := p k) (j := j) hk
    rw [mul_single_one_mul_entry] at hzero
    exact (mul_ne_zero (hp k) hne) hzero
  let f : A → B := fun k => ⟨p k, hToB k⟩
  have hf : Function.Injective f :=
    fun _ _ he => Subtype.ext (p.injective (congrArg Subtype.val he))
  have hCard : A.card ≤ B.card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hSubset : B ⊆ A := by
    intro k hk
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, hij.le.trans (Finset.mem_filter.mp hk).2⟩
  have hNe : B ≠ A := by
    intro heq
    have hi : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
    rw [← heq] at hi
    exact (not_le_of_gt hij) (Finset.mem_filter.mp hi).2
  exact (not_lt_of_ge hCard) (Finset.card_lt_card (lt_of_le_of_ne hSubset hNe))

/-- In a complex eigenbasis with a grade-reversing involution, conjugation
of real matrices is entrywise conjugation combined with that permutation. -/
def IsRealUnderBlockReversal (σ : Equiv.Perm I) (M : Matrix I I ℂ) : Prop :=
  ∀ i j, star (M (σ i) (σ j)) = M i j

/-- The matrix of the Cartan involution in the paired complex basis. -/
def blockReversalCartan (σ : Equiv.Perm I) (M : Matrix I I ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => -M (σ j) (σ i)

omit [Fintype I] [DecidableEq I] in
theorem blockReversalCartan_preserves_blockTriangular (e : I → ℤ) (σ : Equiv.Perm I)
    (he : ∀ i j, e i < e j → e (σ j) < e (σ i)) {M : Matrix I I ℂ}
    (hM : M.BlockTriangular (OrderDual.toDual ∘ e)) :
    (blockReversalCartan σ M).BlockTriangular (OrderDual.toDual ∘ e) := by
  intro i j hij
  change -M (σ j) (σ i) = 0
  rw [hM (he i j hij), neg_zero]

omit [Fintype I] [DecidableEq I] in
private theorem realBlockTriangular_isBlockDiagonal (e : I → ℤ) (σ : Equiv.Perm I)
    (he : ∀ i j, e i < e j → e (σ j) < e (σ i)) {M : Matrix I I ℂ}
    (hM : M.BlockTriangular (OrderDual.toDual ∘ e)) (hReal : IsRealUnderBlockReversal σ M) :
    ∀ i j, e i ≠ e j → M i j = 0 := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hM h
  · rw [← hReal i j, hM (he j i h), star_zero]

/-- The real normalizer of the upper block parabolic Lie algebra is the
block diagonal group in a paired complex basis. -/
def BlockRealParabolicNormalizerStatement : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (e : I → ℤ) (σ : Equiv.Perm I),
    (∀ i j, e i < e j → e (σ j) < e (σ i)) →
    ∀ g : (Matrix I I ℂ)ˣ, IsRealUnderBlockReversal σ (g : Matrix I I ℂ) →
      ((∀ M : Matrix I I ℂ, M.BlockTriangular (OrderDual.toDual ∘ e) →
        ((↑(g⁻¹) : Matrix I I ℂ) * M * (g : Matrix I I ℂ)).BlockTriangular (OrderDual.toDual ∘ e)) ↔
      g ∈ blockLeviSubgroup ℂ e)

theorem blockRealParabolicNormalizer : BlockRealParabolicNormalizerStatement := by
  intro I _ _ e σ he g hReal
  constructor
  · intro hg
    exact (mem_blockLeviSubgroup ℂ e).mpr
      (realBlockTriangular_isBlockDiagonal e σ he (blockTriangular_of_normalizes e g hg) hReal)
  · intro hg M hM
    have hUp (u : (Matrix I I ℂ)ˣ) (hu : u ∈ blockLeviSubgroup ℂ e) :
        (u : Matrix I I ℂ).BlockTriangular (OrderDual.toDual ∘ e) :=
      fun i j (hij : e i < e j) => (mem_blockLeviSubgroup ℂ e).mp hu i j hij.ne
    exact ((hUp g⁻¹ ((blockLeviSubgroup ℂ e).inv_mem hg)).mul hM).mul (hUp g hg)

end Langlands.RealReductive
