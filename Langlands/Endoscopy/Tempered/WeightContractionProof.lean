import Langlands.Endoscopy.Tempered.WeightContractionStatement

/-! # Interpolation of diagonal weights and integral contraction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
namespace WeightContraction

variable {F E ι : Type} [Field F] [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι]
  {Y : Type} [AddCommGroup Y] [Module F Y] {G : Type} [Group G] [MulAction G Y]
  (C : Y →ₗ[F] Matrix ι ι E) (M : Subring (Matrix ι ι E)) (d : ι → ℤ)
  (p : Fˣ) (g : G)

omit [Fintype ι] [DecidableEq ι] in
private theorem interpolate (hp : Function.Injective (fun k : ℤ => (p : F) ^ k))
    (hg : ∀ (z : Y) i j, C (g • z) i j = (p : F) ^ (d i - d j) • C z i j)
    (s : Finset ℤ) (z : Y) (hz : ∀ i j, C z i j ≠ 0 → d i - d j ∈ s) (f : ℤ → F) :
    ∃ y : Y, ∀ i j, C y i j = f (d i - d j) • C z i j := by
  induction s using Finset.induction_on generalizing z f with
  | empty =>
    refine ⟨0, fun i j => ?_⟩
    have h : C z i j = 0 := Classical.byContradiction fun hn => Finset.notMem_empty _ (hz i j hn)
    rw [map_zero, Matrix.zero_apply, h, smul_zero]
  | @insert a s _ ih =>
    let w := g • z - (p : F) ^ a • z
    have hw (i j : ι) :
        C w i j = ((p : F) ^ (d i - d j) - (p : F) ^ a) • C z i j := by
      dsimp only [w]
      rw [map_sub, Matrix.sub_apply, hg, map_smul C ((p : F) ^ a), Matrix.smul_apply,
        sub_smul]
    have hs (i j : ι) (hne : C w i j ≠ 0) : d i - d j ∈ s := by
      have hn : C z i j ≠ 0 := fun h => hne (by rw [hw, h, smul_zero])
      rcases Finset.mem_insert.mp (hz i j hn) with h | h
      · exact (hne (by rw [hw, h, sub_self, zero_smul])).elim
      · exact h
    let q (k : ℤ) := (f k - f a) / ((p : F) ^ k - (p : F) ^ a)
    obtain ⟨y, hy⟩ := ih w hs q
    refine ⟨y + f a • z, fun i j => ?_⟩
    rw [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, hy, hw,
      smul_smul, ← add_smul]
    by_cases h : d i - d j = a
    · rw [h, sub_self, mul_zero, zero_add]
    · have hn : (p : F) ^ (d i - d j) - (p : F) ^ a ≠ 0 :=
        sub_ne_zero.mpr (hp.ne h)
      dsimp only [q]
      rw [div_mul_cancel₀ _ hn, sub_add_cancel]

private theorem integral (hm : ∀ z ∈ M, (p : F) • z ∈ M)
    (hd : ∀ a, degreeProjector E d a ∈ M) (f : ℤ → ℕ) (z y : Matrix ι ι E) (hz : z ∈ M)
    (hy : ∀ i j, y i j = (p : F) ^ f (d i - d j) • z i j) : y ∈ M := by
  let s := Finset.univ.image d
  let D := degreeProjector E d
  have h : y = ∑ a ∈ s, ∑ b ∈ s, (p : F) ^ f (a - b) • (D a * z * D b) := by
    ext i j
    have hs (l : ι) : d l ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rw [hy, Matrix.sum_apply, Finset.sum_eq_single_of_mem (d i) (hs i)]
    · rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (d j) (hs j)]
      · simp [D, degreeProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
      · intro b _ hb
        simp [D, degreeProjector, Matrix.mul_diagonal, Ne.symm hb]
    · intro a _ ha
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [D, degreeProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, Ne.symm ha]
  rw [h]
  refine M.sum_mem fun a _ => M.sum_mem fun b _ => ?_
  have hx : D a * z * D b ∈ M := M.mul_mem (M.mul_mem (hd a) hz) (hd b)
  induction f (a - b) with
  | zero => rwa [pow_zero, one_smul]
  | succ n ih =>
    rw [pow_succ', mul_smul]
    exact hm _ ih

end WeightContraction

open WeightContraction in
theorem weightContraction : WeightContractionStatement := by
  intro F E ι _ _ _ _ _ Y _ _ G _ _ C M d p g hp hm hd hg x hx hpos
  constructor
  · apply integral M d p hm hd (fun k => (k - 1).toNat) _ _ hx
    intro i j
    rw [Units.smul_def, map_smul, Matrix.smul_apply, hg, smul_smul, Units.val_inv_eq_inv_val]
    by_cases he : C x i j = 0
    · rw [he, smul_zero, smul_zero]
    have hn : 0 ≤ d i - d j - 1 := by have := hpos i j he; omega
    rw [← zpow_natCast, Int.toNat_of_nonneg hn, zpow_sub₀ (Units.ne_zero _) (d i - d j) 1,
      zpow_one, div_eq_mul_inv, mul_comm]
  · intro r hr
    let s := Finset.univ.image (fun ij : ι × ι => d ij.1 - d ij.2)
    have hs (i j : ι) (_ : C r i j ≠ 0) : d i - d j ∈ s :=
      Finset.mem_image_of_mem _ (Finset.mem_univ (i,j))
    let f (k : ℤ) := (-k).toNat
    obtain ⟨y, hy⟩ := interpolate C d p g hp hg s r hs (fun k => (p : F) ^ f k)
    have hM := integral M d p hm hd f _ _ hr hy
    refine ⟨g⁻¹ • r - y, ?_, fun i j hn => ?_⟩
    · rw [sub_right_comm, sub_self, zero_sub, map_neg]
      exact M.neg_mem hM
    · by_contra! h
      have e := hg (g⁻¹ • r) i j
      rw [smul_inv_smul] at e
      have hle : 0 ≤ -(d i - d j) := by omega
      apply hn
      rw [map_sub, Matrix.sub_apply, hy, e, smul_smul]
      dsimp only [f]
      rw [← zpow_natCast,
        Int.toNat_of_nonneg hle, ← zpow_add₀ (Units.ne_zero _), neg_add_cancel, zpow_zero,
        one_smul, sub_self]

end Langlands.Endoscopy.Tempered
