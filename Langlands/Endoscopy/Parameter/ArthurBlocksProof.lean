import Langlands.Endoscopy.Parameter.TensorBlocks

/-! # Proof of the block form of the associated L-parameter of an A-parameter

`arthurBlocks` proves `ArthurBlocksStatement`. The associated L-parameter evaluates the
Arthur `SL₂` at `diag(s, s⁻¹)`, `s = |w|^(1/2)` for the Artin norm, and `S_b` takes this
element to the diagonal matrix with entries `s^(b-1-2j)` (`arthurEntry_diag2`). Each block
`τ ⊠ S_a ⊠ S_b` is therefore block-diagonal over `j < b` with blocks
`τ |·|^((b-1-2j)/2) ⊠ S_a` (`blockDiagonal'_regroup`), and the enumeration `σ` relists these
blocks (`blockDiagonal'_submatrix_sigmaCongrLeft`).
-/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open LocalKind Matrix Polynomial

universe u

namespace ArthurBlocks

/-- `S_n` at `diag(s, s⁻¹)` is diagonal with entries `s ^ (n - 1 - 2j)`. -/
theorem arthurEntry_diag2 (n : ℕ+) {s : ℂ} (hs : s ≠ 0) (i j : Fin n) :
    GlobalGL.arthurEntry n (SpecialLinearGroup.diag2 s hs) i j =
      if i = j then s ^ (((n : ℕ) : ℤ) - 1 - 2 * (j : ℕ)) else 0 := by
  unfold GlobalGL.arthurEntry
  rw [SpecialLinearGroup.diag2_coe' hs]
  have hpoly : (C (!![s, 0; 0, s⁻¹] 0 0) + C (!![s, 0; 0, s⁻¹] 1 0) * X) ^ ((n : ℕ) - 1 - j.val) *
      (C (!![s, 0; 0, s⁻¹] 0 1) + C (!![s, 0; 0, s⁻¹] 1 1) * X) ^ j.val =
      C (s ^ ((n : ℕ) - 1 - j.val) * s⁻¹ ^ j.val) * X ^ j.val := by
    have h00 : !![s, 0; 0, s⁻¹] 0 0 = s := rfl
    have h10 : !![s, 0; 0, s⁻¹] 1 0 = 0 := rfl
    have h01 : !![s, 0; 0, s⁻¹] 0 1 = 0 := rfl
    have h11 : !![s, 0; 0, s⁻¹] 1 1 = s⁻¹ := rfl
    rw [h00, h10, h01, h11]
    simp only [C_0, zero_mul, add_zero, zero_add, mul_pow]
    rw [← C_pow, ← C_pow, ← mul_assoc, ← C_mul]
  rw [hpoly, coeff_C_mul_X_pow]
  have hj : (j : ℕ) < n := j.isLt
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [show ((n : ℕ) : ℤ) - 1 - 2 * (i : ℕ) = (((n : ℕ) - 1 - (i : ℕ) : ℕ) : ℤ) - (i : ℕ) by omega,
      zpow_sub₀ hs, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [hij, hij', ↓reduceIte]

/-- `S_n` at the diagonal element `diag(ν^(1/2)(w), ν^(-1/2)(w))` of a Weil norm. -/
theorem arthurEntry_diagonal {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ν : WeilNorm W) (w : W) (n : ℕ+) (i j : Fin n) :
    GlobalGL.arthurEntry n (ν.diagonal w) i j =
      if i = j then (ν.half w : ℂ) ^ (((n : ℕ) : ℤ) - 1 - 2 * (j : ℕ)) else 0 :=
  arthurEntry_diag2 n (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ν.positive w)).ne') i j

/-- Relisting the blocks of a block-diagonal matrix through a bijection of the block
indices. -/
theorem blockDiagonal'_submatrix_sigmaCongrLeft {κ ι : Type*} [DecidableEq κ] [DecidableEq ι]
    {X : ι → Type*} (σ : κ ≃ ι) (M : ∀ q, Matrix (X q) (X q) ℂ) :
    (blockDiagonal' M).submatrix (Equiv.sigmaCongrLeft σ) (Equiv.sigmaCongrLeft σ) =
      blockDiagonal' fun k => M (σ k) := by
  ext ⟨k, x⟩ ⟨k', y⟩
  by_cases hk : k = k'
  · subst hk
    rw [submatrix_apply, blockDiagonal'_apply_eq]
    exact blockDiagonal'_apply_eq M (σ k) x y
  · rw [blockDiagonal'_apply_ne _ _ _ hk]
    exact blockDiagonal'_apply_ne M x y (σ.injective.ne hk)

/-- A block-diagonal matrix whose blocks are themselves diagonal in a second coordinate
`j` is block-diagonal over the pairs `(i, j)`. -/
theorem blockDiagonal'_regroup {ι : Type*} [DecidableEq ι] {Y B : ι → Type*}
    [∀ i, DecidableEq (B i)] (A : ∀ i, Matrix (Y i × B i) (Y i × B i) ℂ)
    (P : ∀ q : Σ i, B i, Matrix (Y q.1) (Y q.1) ℂ)
    (hA : ∀ i x y (j j' : B i), A i (x, j) (y, j') = if j = j' then P ⟨i, j⟩ x y else 0)
    (i i' : ι) (j : B i) (j' : B i') (x : Y i) (y : Y i') :
    blockDiagonal' A ⟨i, (x, j)⟩ ⟨i', (y, j')⟩ = blockDiagonal' P ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, y⟩ := by
  by_cases hi : i = i'
  · subst hi
    rw [blockDiagonal'_apply_eq, hA]
    by_cases hj : j = j'
    · subst hj
      rw [blockDiagonal'_apply_eq]
      simp
    · rw [blockDiagonal'_apply_ne P x y (fun h => hj (eq_of_heq (Sigma.mk.inj h).2))]
      simp [hj]
  · rw [blockDiagonal'_apply_ne _ _ _ hi]
    exact (blockDiagonal'_apply_ne P (k := ⟨i, j⟩) (k' := ⟨i', j'⟩) x y
      (fun h => hi (congrArg Sigma.fst h))).symm

end ArthurBlocks

open ArthurBlocks in
/-- An A-parameter conjugate by `g` to the block-diagonal sum of the blocks
`τ i ⊠ S_(a i) ⊠ S_(b i)` has associated L-parameter conjugate by `g` to the
block-diagonal sum of the blocks `τ i |·|^((b i - 1 - 2j)/2) ⊠ S_(a i)`. -/
theorem arthurBlocks : ArthurBlocksStatement.{u} := by
  intro p _ F E N r ψ h τ a b e g hψ R σ
  -- `reg ⟨⟨i, j⟩, x⟩ = ⟨i, (x, j)⟩` and `f ⟨k, x⟩ = ⟨(σ k).1, (x, (σ k).2)⟩`.
  let reg : (Σ q : Σ i, Fin (b i), Fin (h q.1) × Fin (a q.1)) ≃
      Σ i, (Fin (h i) × Fin (a i)) × Fin (b i) :=
    (Equiv.sigmaAssoc (fun i (_ : Fin (b i)) => Fin (h i) × Fin (a i))).trans
      (Equiv.sigmaCongrRight fun i => (Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _))
  let f : (Σ k, Fin (h (σ k).1) × Fin (a (σ k).1)) ≃
      Σ i, (Fin (h i) × Fin (a i)) × Fin (b i) :=
    (Equiv.sigmaCongrLeft σ (β := fun q => Fin (h q.1) × Fin (a q.1))).trans reg
  refine ⟨f.trans e, fun t => ?_⟩
  let P : ∀ q : Σ i, Fin (b i), Matrix (Fin (h q.1) × Fin (a q.1)) (Fin (h q.1) × Fin (a q.1)) ℂ :=
    fun q => blockEntry F E (τ q.1) (((b q.1 : ℕ) : ℤ) - 1 - 2 * (q.2 : ℕ)) (a q.1) t
  have key : (blockDiagonal' fun i =>
      arthurBlock (τ i) (a i) (b i) (t, (artinNorm F E).diagonal t.1)).submatrix f f =
      blockFamily F E (fun k => τ (σ k).1) (fun k => ((b (σ k).1 : ℕ) : ℤ) - 1 - 2 * ((σ k).2 : ℕ))
        (fun k => a (σ k).1) t := by
    ext ⟨k, x⟩ ⟨k', y⟩
    have h1 := blockDiagonal'_regroup (fun i =>
        arthurBlock (τ i) (a i) (b i) (t, (artinNorm F E).diagonal t.1)) P (by
          intro i x y j j'
          simp only [arthurBlock, P, blockEntry, arthurEntry_diagonal]
          split_ifs with hj
          · subst hj
            ring
          · simp) (σ k).1 (σ k').1 (σ k).2 (σ k').2 x y
    have h2 := congrFun (congrFun (blockDiagonal'_submatrix_sigmaCongrLeft σ P) ⟨k, x⟩) ⟨k', y⟩
    exact h1.trans h2
  calc (g : Matrix (Fin N) (Fin N) ℂ) * ((associatedArtinRep ψ).val t).val
      = (g : Matrix (Fin N) (Fin N) ℂ) * (ψ.val (t, (artinNorm F E).diagonal t.1)).val := rfl
    _ = Matrix.reindex e e (Matrix.blockDiagonal' fun i =>
          arthurBlock (τ i) (a i) (b i) (t, (artinNorm F E).diagonal t.1)) *
          (g : Matrix (Fin N) (Fin N) ℂ) := hψ _
    _ = _ := by
      rw [← key]
      congr 1
      ext x y
      simp [Matrix.reindex_apply]

end Langlands.Endoscopy.Parameter
