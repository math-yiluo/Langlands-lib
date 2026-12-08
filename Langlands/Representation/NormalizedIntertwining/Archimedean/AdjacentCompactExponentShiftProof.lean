import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentCompactExponentShift
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockFlatWeight
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.Geometric.StandardIntersectionsProof

/-! # Exponent shifts in compact coordinates -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Geometric FlatSection
open scoped Matrix

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ}

private def blockCut (B : BlockShape N) (r : ℕ) : ℕ :=
  ∑ l ∈ Finset.range r, if h : l < B.length then B.size ⟨l, h⟩ else 0

private theorem blockCut_succ (B : BlockShape N) (i : Fin B.length) :
    blockCut B (i.val + 1) = blockCut B i.val + B.size i := by
  simp [blockCut, Finset.sum_range_succ, i.isLt]

private theorem blockCut_end (B : BlockShape N) : blockCut B B.length = N := by
  calc
    blockCut B B.length = ∑ i : Fin B.length, B.size i := by
      rw [blockCut, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt
    _ = N := B.sum_eq

private theorem index_val_eq_blockCut (B : BlockShape N) (i : Fin B.length)
    (q : Fin (B.size i)) : (B.index i q).val = blockCut B i.val + q.val := by
  change ((finCongr B.sum_eq) (finSigmaFinEquiv ⟨i, q⟩)).val = _
  rw [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, blockCut,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dite_eq_left (l.isLt.trans i.isLt)]
  rfl

private theorem blockCut_le_iff (B : BlockShape N) {r : ℕ} (hr : r ≤ B.length) (a : Fin N) :
    blockCut B r ≤ a.val ↔ r ≤ (blockIndex B a).val := by
  rcases hr.lt_or_eq with hr | rfl
  · let i : Fin B.length := ⟨r, hr⟩
    let first := B.index i ⟨0, B.positive i⟩
    have hfirst : first.val = blockCut B r := by
      simp [first, i, index_val_eq_blockCut]
    rw [← hfirst]
    change first ≤ a ↔ i ≤ blockIndex B a
    constructor
    · intro h
      simpa only [first, blockIndex_index] using blockIndex_monotone B h
    · obtain ⟨⟨b, q⟩, rfl⟩ := B.indexEquiv.surjective a
      change i ≤ blockIndex B (B.index b q) → first ≤ B.index b q
      rw [blockIndex_index]
      intro h
      rcases h.lt_or_eq with h | rfl
      · exact (B.index_lt_index_of_block_lt h _ _).le
      · exact (index_strictMono B i).monotone (show (0 : ℕ) ≤ q.val by omega)
  · rw [blockCut_end]
    exact iff_of_false (Nat.not_le_of_lt a.isLt) (Nat.not_le_of_lt (blockIndex B a).isLt)

private theorem re_tailGram_eq_gramDet (B : BlockShape N) {r : ℕ} (hr : r ≤ B.length)
    (g : Langlands.GeneralLinear N F) :
    RCLike.re (tailGram B r g) = BorelFlatWeight.gramDet (blockCut B r) g.val := by
  unfold BorelFlatWeight.gramDet ComplexGramFormula.gram
  apply congrArg (fun M : Matrix (Fin N) (Fin N) F => RCLike.re M.det)
  apply Matrix.ext
  intro a b
  change (if r ≤ (blockIndex B a).val ∧ r ≤ (blockIndex B b).val then
    (g.val * g.valᴴ) a b else (1 : Matrix (Fin N) (Fin N) F) a b) =
    (if blockCut B r ≤ a.val ∧ blockCut B r ≤ b.val then
      (g.val * (g.val.map (starRingEnd F))ᵀ) a b else (1 : Matrix (Fin N) (Fin N) F) a b)
  simp only [blockCut_le_iff B hr]
  rfl

private theorem blockLogWeight_eq_tailGram (B : BlockShape N) (i : Fin B.length)
    (g : Langlands.GeneralLinear N F) :
    blockLogWeight B i g =
      (Module.finrank ℝ F / 2 : ℝ) *
        (Real.log (RCLike.re (tailGram B i.val g)) -
          Real.log (RCLike.re (tailGram B (i.val + 1) g))) := by
  let logGram (r : ℕ) := Real.log (BorelFlatWeight.gramDet r g.val)
  rw [re_tailGram_eq_gramDet B i.isLt.le, re_tailGram_eq_gramDet B i.isLt, blockCut_succ]
  unfold blockLogWeight BorelFlatWeight.logWeight
  simp_rw [Real.log_div (BorelFlatWeight.gramDet_pos g _).ne'
    (BorelFlatWeight.gramDet_pos g _).ne', index_val_eq_blockCut]
  change (∑ q : Fin (B.size i), (Module.finrank ℝ F / 2 : ℝ) *
      (logGram (blockCut B i.val + q.val) - logGram (blockCut B i.val + q.val + 1))) = _
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun q => logGram (blockCut B i.val + q) - logGram (blockCut B i.val + q + 1))]
  congr 1
  simpa only [Nat.add_zero, Nat.add_assoc] using
    Finset.sum_range_sub' (fun q => logGram (blockCut B i.val + q)) (B.size i)

/-- The multiplier for changing exponents is the block flat weight. -/
theorem exponentWeight_eq_blockFlatWeight (B : BlockShape N) (d : Fin B.length → ℂ) :
    exponentWeight (F := F) B d = (blockFlatWeight F B).toFun d := by
  funext g
  unfold exponentWeight FlatWeight.toFun
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((Module.finrank ℝ F / 2 : ℝ) *
      (Real.log (RCLike.re (tailGram B i.val g)) -
        Real.log (RCLike.re (tailGram B (i.val + 1) g))) : ℝ) : ℂ) * d i =
    d i * (blockLogWeight B i g : ℂ)
  rw [blockLogWeight_eq_tailGram, mul_comm]

/-- Pulling exponents back along a consecutive block refinement preserves the multiplier. -/
theorem exponentWeight_refinement {C D : BlockShape N} (S : BlockRefinement D)
    (e : ((i : Fin D.length) × Fin (S i).length) ≃ Fin C.length)
    (hs : ∀ a, (S a.1).size a.2 = C.size (e a))
    (hc : ∀ (i : Fin D.length) (j : Fin (S i).length) (q : Fin ((S i).size j)),
      D.index i ((S i).index j q) = C.index (e ⟨i, j⟩) (Fin.cast (hs ⟨i, j⟩) q))
    (v : Fin D.length → ℂ) :
    exponentWeight (F := F) C (fun b => v (e.symm b).1) = exponentWeight D v := by
  rw [exponentWeight_eq_blockFlatWeight, exponentWeight_eq_blockFlatWeight,
    blockFlatWeight_toFun, blockFlatWeight_toFun]
  congr 1
  funext a
  change v (e.symm (blockIndex C a)).1 = v (blockIndex D a)
  obtain ⟨⟨i, p⟩, rfl⟩ := D.indexEquiv.surjective a
  obtain ⟨⟨j, q⟩, rfl⟩ := (S i).indexEquiv.surjective p
  change v (e.symm (blockIndex C (D.index i ((S i).index j q)))).1 =
    v (blockIndex D (D.index i ((S i).index j q)))
  rw [blockIndex_index, hc, blockIndex_index, e.symm_apply_apply]

private theorem exponentWeight_parabolic_unitary {B : BlockShape N} (d : Fin B.length → ℂ)
    (p : B.parabolic F) (k : unitaryCompact F N) :
    exponentWeight B d (p.val * k.val) = leviPower B d (B.leviProjection F p) := by
  obtain ⟨u, hu, hp⟩ := LeviTensor.eq_unipotent_mul_leviEmbedding p
  rw [hp, exponentWeight_eq_blockFlatWeight]
  exact (blockFlatWeight F B).toFun_iwasawa d ⟨u, hu⟩ (B.leviProjection F p) k

/-- Left multiplication by a parabolic element contributes its determinant character. -/
theorem exponentWeight_parabolic_mul {B : BlockShape N} (d : Fin B.length → ℂ)
    (p : B.parabolic F) (g : Langlands.GeneralLinear N F) :
    exponentWeight B d (p.val * g) =
      leviPower B d (B.leviProjection F p) * exponentWeight B d g := by
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_unitary (B := B) g
  rw [← mul_assoc]
  change exponentWeight B d ((p * q).val * k.val) =
    leviPower B d (B.leviProjection F p) * exponentWeight B d (q.val * k.val)
  rw [exponentWeight_parabolic_unitary, exponentWeight_parabolic_unitary, map_mul, leviPower_mul]

private theorem titsLift_mem_unitaryCompact (τ : Equiv.Perm (Fin N)) :
    titsLift F τ ∈ unitaryCompact F N := by
  unfold titsLift
  apply (unitaryCompact F N).mul_mem
  · change (permutation N F τ).val ∈ Matrix.unitaryGroup (Fin N) F
    rw [permutation_coe, Matrix.mem_unitaryGroup_iff]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, inv_inv,
      ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · change Matrix.diagonal (fun a => (-1 : F) ^ titsExponent τ a) ∈ Matrix.unitaryGroup (Fin N) F
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp [Matrix.diagonal_mul_diagonal, ← mul_pow]

section Adjacent

variable (B : BlockShape N) (l : ℕ) (hl : l + 1 < B.length)

local notation "σ" => B.adjacentSwap l hl
local notation "Bₛ" => B.permute σ
local notation "Bₘ" => B.adjacentMerge l hl
local notation "collapse" => B.adjacentCollapse l hl

private theorem adjacentSwap_inv : σ⁻¹ = σ := Equiv.swap_inv _ _

private theorem adjacentCollapse_swap (b : Fin B.length) : collapse (σ b) = collapse b := by
  let i : Fin B.length := ⟨l, by omega⟩
  let j : Fin B.length := ⟨l + 1, hl⟩
  change collapse (Equiv.swap i j b) = collapse b
  by_cases hi : b = i
  · rw [hi, Equiv.swap_apply_left, B.adjacentCollapse_eq_iff]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  by_cases hj : b = j
  · rw [hj, Equiv.swap_apply_right, B.adjacentCollapse_eq_iff]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem blockIndex_adjacentMerge_swap (a : Fin N) :
    blockIndex Bₘ a = collapse (blockIndex Bₛ a) := by
  apply Fin.ext
  have h := congrArg (fun D : BlockShape N => (blockIndex D a).val)
    (B.adjacentMerge_permute_adjacentSwap l hl)
  change (blockIndex ((Bₛ).adjacentMerge l hl) a).val = (blockIndex Bₘ a).val at h
  rw [BlockShape.blockIndex_adjacentMerge Bₛ l hl a] at h
  exact h.symm

private theorem weylRepresentative_mem_mergedParabolic :
    weylRepresentative F B σ ∈ (Bₘ).parabolic F := by
  rw [mem_parabolic_iff_blockIndex]
  intro a b hab
  rw [weylRepresentative, adjacentSwap_inv, titsLift, permutation_mul_entry]
  have hne : (B.blockPermutation σ).symm a ≠ b := by
    intro he
    have hperm : a = B.blockPermutation σ b := by
      simpa only [Equiv.apply_symm_apply] using congrArg (B.blockPermutation σ) he
    have hblock : blockIndex Bₘ a = blockIndex Bₘ b := by
      rw [hperm, blockIndex_adjacentMerge_swap, CuspidalSupport.blockIndex_blockPermutation,
        show (σ).symm = σ from adjacentSwap_inv B l hl, adjacentCollapse_swap,
        B.blockIndex_adjacentMerge]
    exact hab.ne hblock.symm
  change Matrix.diagonal (fun c => (-1 : F) ^ titsExponent (B.blockPermutation σ) c)
    ((B.blockPermutation σ).symm a) b = 0
  exact Matrix.diagonal_apply_ne _ hne

private theorem constant_on_adjacentCollapse (d : Fin B.length → ℂ)
    (hd : d ⟨l, by omega⟩ = d ⟨l + 1, hl⟩) {b b' : Fin B.length}
    (h : collapse b = collapse b') : d b = d b' := by
  have hl' : l < B.length := by omega
  rcases (B.adjacentCollapse_eq_iff l hl b b').mp h with rfl | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rfl
  · rw [show b = ⟨l, hl'⟩ from Fin.ext h₁, show b' = ⟨l + 1, hl⟩ from Fin.ext h₂]
    exact hd
  · rw [show b = ⟨l + 1, hl⟩ from Fin.ext h₁, show b' = ⟨l, hl'⟩ from Fin.ext h₂]
    exact hd.symm

/-- A shift equal on the two exchanged blocks contributes the same multiplier to
the integrand and its target, at every group argument. -/
private theorem exponentWeight_adjacent (d : Fin B.length → ℂ)
    (hd : d ⟨l, by omega⟩ = d ⟨l + 1, hl⟩)
    (x : InversionCoordinates B σ → F) (g : Langlands.GeneralLinear N F) :
    exponentWeight B d ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g) =
      exponentWeight (permutedShape B σ) (permutedParameter σ d) g := by
  let hsurj := B.adjacentCollapse_surjective l hl
  let v : Fin (Bₘ).length → ℂ := fun b => d (Function.surjInv hsurj b)
  have hv (b : Fin B.length) : v (collapse b) = d b :=
    constant_on_adjacentCollapse B l hl d hd (Function.surjInv_eq hsurj (collapse b))
  have hsource : exponentWeight (F := F) B d = exponentWeight Bₘ v := by
    have h := exponentWeight_refinement (F := F) (B.adjacentRefinement l hl)
      (B.adjacentBlockEquiv l hl) (B.adjacentBlock_size l hl) (B.adjacent_index l hl) v
    simpa only [B.adjacentBlockEquiv_symm_fst, hv] using h
  have htarget :
      exponentWeight (F := F) (permutedShape B σ) (permutedParameter σ d) =
        exponentWeight Bₘ v := by
    have hparam : (fun b => v ((B.adjacentSwapBlockEquiv l hl).symm b).1) =
        permutedParameter σ d := by
      funext b
      change v ((B.adjacentBlockEquiv l hl).symm b).1 = d (σ⁻¹ b)
      rw [B.adjacentBlockEquiv_symm_fst, hv, adjacentSwap_inv]
      exact constant_on_adjacentCollapse B l hl d hd (adjacentCollapse_swap B l hl b).symm
    have h := exponentWeight_refinement (F := F) (B.adjacentSwapRefinement l hl)
      (B.adjacentSwapBlockEquiv l hl) (B.adjacentSwapBlock_size l hl)
      (B.adjacentSwap_index l hl) v
    rw [hparam] at h
    exact (congrArg (fun e => exponentWeight (F := F) (B.permute e) (permutedParameter σ d))
      (adjacentSwap_inv B l hl)).trans h
  let w := weylRepresentative F B σ
  let q : (Bₘ).parabolic F := ⟨w⁻¹, inv_mem (weylRepresentative_mem_mergedParabolic B l hl)⟩
  have hq : q.val ∈ unitaryCompact F N := inv_mem (titsLift_mem_unitaryCompact _)
  have hqpower : leviPower Bₘ v ((Bₘ).leviProjection F q) = 1 := by
    have h := exponentWeight_parabolic_unitary v q (1 : unitaryCompact F N)
    rw [Subgroup.coe_one, mul_one] at h
    rw [← h]
    exact exponentWeight_unitary Bₘ v ⟨q.val, hq⟩
  let r : (permutedShape B σ).parabolic F :=
    ⟨inversionRadical F B σ x, (permutedShape B σ).radicalMatrix_mem_parabolic F _⟩
  have hr : (permutedShape B σ).leviProjection F r = 1 :=
    (permutedShape B σ).radicalMatrix_mem_unipotentRadical F _
  rw [hsource, mul_assoc]
  change exponentWeight Bₘ v (q.val * (r.val * g)) = _
  rw [exponentWeight_parabolic_mul, hqpower, one_mul, ← htarget, exponentWeight_parabolic_mul,
    hr, leviPower_one, one_mul]

end Adjacent

/-- The source and target weights agree for an exponent shift constant on the exchanged slots. -/
theorem adjacentCompactExponentShift : AdjacentCompactExponentShiftStatement := by
  intro F _ N B l hl d hd x g
  exact exponentWeight_adjacent B l hl d hd x g

end Langlands.NormalizedIntertwining.Archimedean
