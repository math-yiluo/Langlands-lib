import Langlands.Ngo.Nonstandard.ReflectionComparisonProof
import Langlands.Ngo.Nonstandard.RootScalingProof
import Mathlib.RingTheory.Localization.BaseChange

/-! # Simultaneous scales of paired roots and coroots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.PairedCut
open Langlands.Endoscopy.Nonstandard Langlands.Ngo.Nonstandard
open scoped TensorProduct

variable {D A B : BasedDatum} {ψ : Isogeny A B}

theorem clear_multiple {L : Type*} [AddCommGroup L] (w : ℚ ⊗[ℤ] L) :
    ∃ (s : ℤ) (y : L), s ≠ 0 ∧ (s : ℚ) • w = ratMap L y := by
  obtain ⟨⟨y, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ L 1) w
  refine ⟨s, y, nonZeroDivisors.coe_ne_zero s, ?_⟩
  rw [Int.cast_smul_eq_zsmul, ← Submonoid.smul_def]
  exact hs

theorem pairing_rat (D : BasedDatum) (x : D.X) (y : D.Y) :
    D.pairing (ratMap D.X x) (ratMap D.Y y) = (D.datum.toLinearMap x y : ℚ) := by
  change (1 : ℚ) • ((1 : ℚ) • algebraMap ℤ ℚ (D.datum.toLinearMap x y)) = _
  simp

theorem pairing_ext (D : BasedDatum) {y z : D.YQ}
    (h : ∀ x : D.X, D.pairing (ratMap D.X x) y = D.pairing (ratMap D.X x) z) : y = z := by
  obtain ⟨s, w, hs, hw⟩ := clear_multiple (y - z)
  have hw0 : w = 0 := by
    apply D.datum.flip.toPerfPair.injective
    ext x
    change D.datum.toLinearMap x w = D.datum.toLinearMap x 0
    rw [map_zero, ← Int.cast_eq_zero (α := ℚ), ← pairing_rat, ← hw, map_smul, map_sub, h,
      sub_self, smul_zero]
  rw [hw0, map_zero] at hw
  exact sub_eq_zero.mp ((smul_eq_zero.mp hw).resolve_left (Int.cast_ne_zero.mpr hs))

private theorem reflection (D : BasedDatum) (i : D.I) (x : D.XQ) :
    (D.datum.reflection i).baseChange ℤ ℚ _ _ x =
      x - D.pairing x (ratMap D.Y (D.datum.coroot i)) • ratMap D.X (D.datum.root i) := by
  obtain ⟨s, y, hs, hy⟩ := clear_multiple x
  apply smul_right_injective D.XQ (Int.cast_ne_zero.mpr hs : (s : ℚ) ≠ 0)
  dsimp only
  have ha : (s : ℚ) * D.pairing x (ratMap D.Y (D.datum.coroot i)) =
      (D.datum.toLinearMap y (D.datum.coroot i) : ℚ) := by
    rw [← pairing_rat, ← hy, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [← map_smul _ (s : ℚ) x, smul_sub, ← mul_smul, ha, hy, Int.cast_smul_eq_zsmul]
  change ratMap D.X (D.datum.reflection i y) = _
  rw [RootPairing.reflection_apply, map_sub, map_smul]
  rfl

/-- The positive scale on characters for pullback is the scale on the matching
coroots for pushforward. -/
theorem push_coroot {i : A.I} {j : B.I} {q : ℚ} (h : ScalesRoot ψ i j q) :
    ψ.push (ratMap A.Y (A.datum.coroot i)) = q • ratMap B.Y (B.datum.coroot j) := by
  have hl : MatchesRootLine ψ i j := by
    unfold MatchesRootLine
    rw [h.2, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ h.1.ne')]
  have hn : ratMap A.X (A.datum.root i) ≠ 0 := by
    intro he
    have ha := pairing_rat A (A.datum.root i) (A.datum.coroot i)
    rw [he, map_zero, LinearMap.zero_apply, RootPairing.root_coroot_two] at ha
    norm_num at ha
  apply pairing_ext B
  intro x
  have he := reflectionComparison ψ i j hl (ratMap B.X x)
  rw [reflection, reflection, map_sub, map_smul, h.2, ← mul_smul, mul_comm, ψ.transpose] at he
  rw [map_smul, smul_eq_mul]
  exact smul_left_injective ℚ hn (sub_right_injective he)

/-- One matching of the signed roots, with first-side indices as values. -/
def index (ψ : Isogeny A B) : B.I ≃ A.I := (rootScaling ψ).choose

def scale (ψ : Isogeny A B) (j : B.I) : ℚ := (rootScaling ψ).choose_spec.choose j

theorem scales (ψ : Isogeny A B) (j : B.I) : ScalesRoot ψ (index ψ j) j (scale ψ j) :=
  ((rootScaling ψ).choose_spec.choose_spec j).1

end Langlands.Endoscopy.Weighted.PairedCut
