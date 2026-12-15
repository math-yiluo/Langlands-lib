import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly

/-!
# Proof of the left Speh-block splitting

MW §I.6.3, printed p. 623: `SpehBlockLeftSplitStatement` for p-adic `F`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis Classification Shahidi
  PadicField.TopologicalData

universe uF uV

section Left

/-- MW §I.6.3, printed p. 623: splitting the first Speh block `J(δ, a, b)` of a pair into
`J(δ, a, c) × J(δ, c + 1, b)` reduces holomorphy of `N(σ, J, ·)` to the two shorter pairs. -/
theorem spehBlockLeftSplit : SpehBlockLeftSplitStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' k₁ k₂ k' J hJ0 hJ1
  obtain ⟨n₀, rfl⟩ : ∃ n₀, n = n₀ + 1 := ⟨n - 1, by omega⟩
  let := F.canonicalTopologicalData.topology
  have ha : 0 < (k₁ + 1) * (n₀ + 1) := Nat.mul_pos k₁.succ_pos n₀.succ_pos
  have hb : 0 < (k₂ + 1) * (n₀ + 1) := Nat.mul_pos k₂.succ_pos n₀.succ_pos
  have hc : 0 < (k' + 1) * n' := Nat.mul_pos k'.succ_pos hn'
  have h0 : (k₁ + k₂ + 1 + 1) * (n₀ + 1) = (k₁ + 1) * (n₀ + 1) + (k₂ + 1) * (n₀ + 1) := by
    ring
  have hN : (k₁ + k₂ + 1 + 1) * (n₀ + 1) + (k' + 1) * n' =
      (k₁ + 1) * (n₀ + 1) + (k₂ + 1) * (n₀ + 1) + (k' + 1) * n' := by
    rw [h0]
  obtain ⟨V', hV'⟩ := exists_heq_smoothRep h0 (J 0)
  obtain ⟨ρ, hρ0, hρ1, f, hf⟩ :=
    exists_spehBlock_split_embedding ψ ν n₀ k₁ k₂ δ hδ (J 0) hJ0 V' hV'
  have hB := twoBlocks_heq (Nat.mul_pos (k₁ + k₂ + 1).succ_pos hn) hc
    (Nat.add_pos_left ha ((k₂ + 1) * (n₀ + 1))) hc h0 rfl
  have hπJ : HEq J (pairBlocks (Nat.add_pos_left ha ((k₂ + 1) * (n₀ + 1))) hc V' (J 1)) :=
    (heq_of_eq (eq_pairBlocks _ _ J)).trans
      (pairBlocks_heq _ _ _ _ h0 rfl hV' HEq.rfl)
  have hS := isSpeh_of_isSpehBlock ψ ν hn hδ hJ0
  have hS₁ := isSpeh_of_isSpehBlock ψ ν hn hδ hρ0
  have hS₂ := isSpeh_of_isSpehBlock ψ ν hn hδ hρ1
  have hR := isSpeh_of_isSpehBlock ψ ν hn' hδ' hJ1
  have hfac := (isPairFactorSplitting_spehLeft ψ ν hn hn' hS hS₁ hS₂ hR).congr_left h0 hV'
  have hJ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hJ0
  have hJ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn' hδ' hJ1
  have hρ0i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hρ0
  have hρ1i := isIrreducible_isAdmissible_of_isSpehBlock ψ ν hn hδ hρ1
  have hV'i := isIrreducible_isAdmissible_of_heq h0 hV' hJ0i
  refine ⟨pairBlocks ha hc (ρ 0) (J 1), pairBlocks hb hc (ρ 1) (J 1), hρ0, rfl, hρ1, rfl,
    fun s h₁ h₂ => ?_⟩
  have e₁ : s 0 + spehSplitShift k₁ k₂ 0 = s 0 - ((((k₂ : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp only [spehSplitShift, Matrix.cons_val_zero]
    push_cast
    ring
  have e₂ : s 0 + spehSplitShift k₁ k₂ 1 = s 0 + ((((k₁ : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    simp only [spehSplitShift, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcore := isNormalizedHolomorphicAt_of_firstBlockEmbedding.{uF, uV}
    ((k₁ + 1) * (n₀ + 1)) ((k₂ + 1) * (n₀ + 1)) ((k' + 1) * n') ha hb hc
    (pairBlocks (Nat.add_pos_left ha ((k₂ + 1) * (n₀ + 1))) hc V' (J 1))
    (by intro i; fin_cases i; exacts [hV'i, hJ1i]) ρ
    (by intro i; fin_cases i; exacts [hρ0i, hρ1i]) (spehSplitShift k₁ k₂) f hf hfac
    (pairBlocks ha hc (ρ 0) (J 1)) rfl rfl (pairBlocks hb hc (ρ 1) (J 1)) rfl rfl s
    (by rw [e₁]; exact h₁) (by rw [e₂]; exact h₂)
  exact (isNormalizedHolomorphicAt_congr hN hB hπJ (by exact HEq.rfl)
    (by exact HEq.rfl)).mpr hcore

end Left

end Langlands.NormalizedIntertwining
