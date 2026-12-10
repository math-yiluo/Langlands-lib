import Langlands.Representation.GodementJacquet.RowFrameCoordinates

/-!
# Smooth descent to row frames

A smooth holomorphic family on invertible completions descends through the
lower row projection when it is constant on its fibers. A cutoff supported
among full-rank frames permits extension by zero.
-/

noncomputable section

open Set Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Langlands.GodementJacquet

variable {K : Type*} [RCLike K]

local notation "Sq[" n "]" => Matrix (Fin n) (Fin n) K
local notation "Rect[" a "," b "]" => Matrix (Fin b) (Fin (a + b)) K

variable (K) in
/-- Multiply a fiber-constant family by a cutoff on the full-rank row frames
and extend the resulting descended family to all rectangular matrices. -/
def RowFrameDescentFor : Prop :=
  ∀ (a b : ℕ) (φ : Rect[a,b] → ℝ) (F : ℂ × Sq[a + b] → ℂ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∀ Y ∈ tsupport φ, IsUnit (rectangularRowGram Y)) →
    ContDiffOn ℝ ∞ F (univ ×ˢ {g | IsUnit g}) →
    (∀ g, IsUnit g → Differentiable ℂ (fun u => F (u, g))) →
    (∀ u g h, IsUnit g → IsUnit h →
      trailingBlockRows (a := a) (b := b) g = trailingBlockRows h → F (u, g) = F (u, h)) →
    ∃ Φ : ℂ × Rect[a,b] → ℂ, ContDiff ℝ ∞ Φ ∧
      (∀ Y, Differentiable ℂ (fun u => Φ (u, Y))) ∧
      (∃ S : Set Rect[a,b], IsCompact S ∧ ∀ u Y, Y ∉ S → Φ (u, Y) = 0) ∧
      ∀ u g, IsUnit g →
        Φ (u, trailingBlockRows g) = (φ (trailingBlockRows g) : ℂ) * F (u, g)

theorem rowFrameDescent : RowFrameDescentFor K := by
  classical
  intro a b φ F hφ hcompact hsupport hF hhol hfiber
  let lift (Y : Rect[a,b]) (hy : IsUnit (rectangularRowGram Y)) : Sq[a + b] :=
    appendBlockRows (Classical.choose (exists_appendBlockRows_isUnit (a := a) Y hy)) Y
  have hlift (Y : Rect[a,b]) (hy : IsUnit (rectangularRowGram Y)) :
      IsUnit (lift Y hy) ∧ trailingBlockRows (a := a) (lift Y hy) = Y :=
    ⟨Classical.choose_spec (exists_appendBlockRows_isUnit Y hy),
      trailingBlockRows_appendBlockRows _ _⟩
  let Φ (p : ℂ × Rect[a,b]) : ℂ :=
    if hy : IsUnit (rectangularRowGram p.2) then (φ p.2 : ℂ) * F (p.1, lift p.2 hy) else 0
  have hvalue (u : ℂ) (Y : Rect[a,b]) (g : Sq[a + b]) (hg : IsUnit g)
      (hY : trailingBlockRows (a := a) g = Y) : Φ (u, Y) = (φ Y : ℂ) * F (u, g) := by
    have hy : IsUnit (rectangularRowGram Y) := hY ▸ isUnit_gram_trailingBlockRows g hg
    simp only [Φ, dite_eq_left hy]
    rw [hfiber u (lift Y hy) g (hlift Y hy).1 hg ((hlift Y hy).2.trans hY.symm)]
  have hzero (u : ℂ) (Y : Rect[a,b]) (hY : Y ∉ tsupport φ) : Φ (u, Y) = 0 := by
    simp [Φ, image_eq_zero_of_notMem_tsupport hY]
  refine ⟨Φ, ?_, ?_, ⟨tsupport φ, hcompact, hzero⟩, fun u g hg => hvalue u _ g hg rfl⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hy : IsUnit (rectangularRowGram p.2)
    · obtain ⟨⟨U, s, hU, hp, hs, hsU⟩, _⟩ := rowFrameCoordinates a b p.2 hy
      have hOpen : IsOpen (univ ×ˢ {g : Sq[a + b] | IsUnit g} : Set (ℂ × Sq[a + b])) := by
        refine isOpen_univ.prod ?_
        simp only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact isClosed_singleton.isOpen_compl.preimage continuous_id.matrix_det
      have hFs : ContDiffAt ℝ ∞ F (p.1, s p.2) :=
        hF.contDiffAt (hOpen.mem_nhds ⟨mem_univ _, (hsU p.2 hp).1⟩)
      have hmap : ContDiff ℝ ∞ (fun q : ℂ × Rect[a,b] => (q.1, s q.2)) :=
        contDiff_fst.prodMk (hs.comp contDiff_snd)
      have hcut : ContDiff ℝ ∞ (fun q : ℂ × Rect[a,b] => (φ q.2 : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hφ.comp contDiff_snd)
      apply (hcut.contDiffAt.mul (hFs.comp p hmap.contDiffAt)).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually_mem (hU.mem_nhds hp)] with q hq
      exact hvalue q.1 q.2 (s q.2) (hsU q.2 hq).1 (hsU q.2 hq).2
    · have hnot : p.2 ∉ tsupport φ := fun hp => hy (hsupport _ hp)
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnot)] with q hq
      exact hzero q.1 q.2 hq
  · intro Y
    by_cases hy : IsUnit (rectangularRowGram Y)
    · simp only [Φ, dite_eq_left hy]
      exact (hhol (lift Y hy) (hlift Y hy).1).const_mul (φ Y : ℂ)
    · simp only [Φ, dite_eq_right hy]
      exact differentiable_const (0 : ℂ)

end Langlands.GodementJacquet
