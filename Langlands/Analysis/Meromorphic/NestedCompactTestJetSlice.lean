import Langlands.Analysis.Meromorphic.CompactTestJetSlice

/-! # Nested finite jets of compactly supported slices -/

noncomputable section

open Set TopologicalSpace
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Analysis

variable {W X F : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]

/-- Evaluate a nested finite jet at a pair of points by evaluating the two
coordinates in succession. -/
def nestedCompactTestJetEval (KW : Compacts W) (KX : Compacts X) (qW qX : ℕ) (p : W × X) :
    compactTestJetSpace (F := compactTestJetSpace (F := F) KX qX) KW qW →L[ℂ] F :=
  (compactTestJetEval KX qX p.2).comp (compactTestJetEval KW qW p.1)

/-- Point evaluations separate nested finite jets. -/
theorem nestedCompactTestJetEval_separates
    (KW : Compacts W) (KX : Compacts X) (qW qX : ℕ)
    (J L : compactTestJetSpace (F := compactTestJetSpace (F := F) KX qX) KW qW)
    (h : ∀ p, nestedCompactTestJetEval (F := F) KW KX qW qX p J =
      nestedCompactTestJetEval (F := F) KW KX qW qX p L) : J = L := by
  apply compactTestJetEval_separates KW qW
  intro w
  apply compactTestJetEval_separates KX qX
  intro x
  exact h (w, x)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace F]

/-- Take finite jets successively in the `X` and `W` variables of a smooth
amplitude supported in a fixed product of compacts in those variables. -/
theorem exists_contDiffOn_nestedCompactTestJetSlice
    (KW : Compacts W) (KX : Compacts X) (qW qX : ℕ)
    {s : Set V} (hs : IsOpen s) {A : V × (W × X) → F}
    (hA : ContDiffOn ℝ ∞ A (s ×ˢ univ))
    (hW : ∀ v ∈ s, ∀ w ∉ (KW : Set W), ∀ x, A (v, w, x) = 0)
    (hX : ∀ v ∈ s, ∀ w, ∀ x ∉ (KX : Set X), A (v, w, x) = 0) :
    ∃ J : V → compactTestJetSpace (F := compactTestJetSpace (F := F) KX qX) KW qW,
      ContDiffOn ℝ ∞ J s ∧
      ∀ v ∈ s, ∀ p, nestedCompactTestJetEval (F := F) KW KX qW qX p (J v) = A (v, p) := by
  let B : (V × W) × X → F := fun p => A (p.1.1, p.1.2, p.2)
  have hAssoc : ContDiff ℝ ∞ (fun p : (V × W) × X => (p.1.1, p.1.2, p.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hB : ContDiffOn ℝ ∞ B ((s ×ˢ (univ : Set W)) ×ˢ univ) :=
    hA.comp hAssoc.contDiffOn (fun p hp => ⟨hp.1.1, mem_univ _⟩)
  have hBK : ∀ p ∈ s ×ˢ (univ : Set W), EqOn (fun x => B (p, x)) 0 (KX : Set X)ᶜ :=
    fun p hp x hx => hX p.1 hp.1 p.2 x hx
  let C := compactTestJetSlice KX qX hB hBK
  have hC : ContDiffOn ℝ ∞ C (s ×ˢ univ) :=
    contDiffOn_compactTestJetSlice KX qX (hs.prod isOpen_univ) hB hBK
  have hCW : ∀ v ∈ s, EqOn (fun w => C (v, w)) 0 (KW : Set W)ᶜ := by
    intro v hv w hw
    change C (v, w) = 0
    apply compactTestJetEval_separates KX qX
    intro x
    rw [map_zero, compactTestJetEval_slice KX qX hB hBK ⟨hv, mem_univ _⟩]
    exact hW v hv w hw x
  refine ⟨compactTestJetSlice KW qW hC hCW, ?_, ?_⟩
  · refine @contDiffOn_compactTestJetSlice _ _ _ _ _ _ _ _ _ _ _ _ ?_ KW qW s hs C hC hCW
    exact (isClosed_compactTestJetSpace (F := F) KX qX).isComplete.completeSpace_coe
  · intro v hv ⟨w, x⟩
    change compactTestJetEval (F := F) KX qX x
      (compactTestJetEval KW qW w (compactTestJetSlice KW qW hC hCW v)) = A (v, w, x)
    rw [compactTestJetEval_slice KW qW hC hCW hv,
      compactTestJetEval_slice KX qX hB hBK ⟨hv, mem_univ _⟩]

end Langlands.Analysis
