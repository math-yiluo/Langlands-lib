import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly

/-!
# Proof of the right Speh-block splitting

MW §I.6.3, printed p. 623: `SpehBlockRightSplitStatement` for p-adic `F`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification Shahidi
  PadicField.TopologicalData

universe uF uV

section Right

/-- MW §I.6.3, printed p. 623: splitting the second Speh block of a pair into a block of
length one and the remaining Speh block reduces holomorphy of `N(σ, J, ·)` to the two shorter
pairs. -/
theorem spehBlockRightSplit : SpehBlockRightSplitStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J hJ0 hJ1
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n' = n₀ + 1 := ⟨n' - 1, by omega⟩
  let := F.canonicalTopologicalData.topology
  have ha : 0 < (k + 1) * n := Nat.mul_pos k.succ_pos hn
  have hb : 0 < (0 + 1) * (n₀ + 1) := Nat.mul_pos (0 : ℕ).succ_pos n₀.succ_pos
  have hc : 0 < (k' + 1) * (n₀ + 1) := Nat.mul_pos k'.succ_pos n₀.succ_pos
  have hk : k' + 1 = 0 + k' + 1 := by omega
  have h1 : (k' + 1 + 1) * (n₀ + 1) = (0 + k' + 1 + 1) * (n₀ + 1) := by rw [← hk]
  have h1' : (0 + k' + 1 + 1) * (n₀ + 1) = (0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1) := by
    ring
  have h1'' : (k' + 1 + 1) * (n₀ + 1) = (0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1) :=
    h1.trans h1'
  have hN : (k + 1) * n + (k' + 1 + 1) * (n₀ + 1) =
      (k + 1) * n + ((0 + 1) * (n₀ + 1) + (k' + 1) * (n₀ + 1)) := by
    rw [h1'']
  obtain ⟨V, hV⟩ := exists_heq_smoothRep h1 (J 1)
  have hVs : IsSpehBlock F ψ ν n₀.succ_pos δ' (0 + k' + 1) V :=
    isSpehBlock_of_heq F ψ ν hk hV hJ1
  obtain ⟨W, hW⟩ := exists_heq_smoothRep h1' V
  obtain ⟨ρ, hρ0, hρ1, f, hf⟩ :=
    exists_spehBlock_split_embedding ψ ν n₀ 0 k' δ' hδ' V hVs W hW
  have hJW : HEq (J 1) W := hV.trans hW
  have hB := twoBlocks_heq ha (Nat.mul_pos (k' + 1).succ_pos hn') ha
    (Nat.add_pos_left hb ((k' + 1) * (n₀ + 1))) rfl h1''
  have hπJ : HEq J (pairBlocks ha (Nat.add_pos_left hb ((k' + 1) * (n₀ + 1))) (J 0) W) :=
    (heq_of_eq (eq_pairBlocks _ _ J)).trans
      (pairBlocks_heq _ _ _ _ rfl h1'' HEq.rfl hJW)
  have hS := isSpeh_of_isSpehBlock ψ ν hn hδ hJ0
  have hR := isSpeh_of_isSpehBlock ψ ν hn' hδ' hJ1
  have hR₁ := isSpeh_of_isSpehBlock ψ ν hn' hδ' hρ0
  have hR₂ := isSpeh_of_isSpehBlock ψ ν hn' hδ' hρ1
  have hfac := (isPairFactorSplitting_spehRight ψ ν hn hn' hS hR hR₁ hR₂).congr_contragredient
    h1'' hJW
  have hJ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hJ0
  have hJ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hJ1
  have hρ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hρ0
  have hρ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hρ1
  have hWi := isIrreducible_isAdmissible_of_heq h1'' hJW hJ1i
  refine ⟨pairBlocks ha hb (J 0) (ρ 0), pairBlocks ha hc (J 0) (ρ 1), rfl, hρ0, rfl, hρ1,
    fun s h₁ h₂ => ?_⟩
  have e₁ : s 1 + spehSplitShift 0 k' 0 = s 1 - ((((k' : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp only [spehSplitShift, Matrix.cons_val_zero]
    push_cast
    ring
  have e₂ : s 1 + spehSplitShift 0 k' 1 = s 1 + (((1 : ℝ) / 2 : ℝ) : ℂ) := by
    simp only [spehSplitShift, Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    ring
  have hcore := isNormalizedHolomorphicAt_of_secondBlockEmbedding.{uF, uV}
    ((k + 1) * n) ((0 + 1) * (n₀ + 1)) ((k' + 1) * (n₀ + 1)) ha hb hc
    (pairBlocks ha (Nat.add_pos_left hb ((k' + 1) * (n₀ + 1))) (J 0) W)
    (by intro i; fin_cases i; exacts [hJ0i, hWi]) ρ
    (by intro i; fin_cases i; exacts [hρ0i, hρ1i]) (spehSplitShift 0 k') f hf hfac
    (pairBlocks ha hb (J 0) (ρ 0)) rfl rfl (pairBlocks ha hc (J 0) (ρ 1)) rfl rfl s
    (by rw [e₁]; exact h₁) (by rw [e₂]; exact h₂)
  exact (isNormalizedHolomorphicAt_congr hN hB hπJ (by exact HEq.rfl)
    (by exact HEq.rfl)).mpr hcore

end Right

end Langlands.NormalizedIntertwining
