import Langlands.Endoscopy.Weighted.LocalChamberWall
import Langlands.Endoscopy.Weighted.WeightProjectionProof

/-! # Restriction of positive orthogonal sets to a smaller space of directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily Submodule
open scoped RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {R : Finset E} {S : Finset E'}
  {a : Submodule ℝ E} {b : Submodule ℝ E'}

/-- A chamber containing a direction in its closure supplies a maximizing
vertex for that direction. -/
def SupportsChambers (R : Finset E) (a : Submodule ℝ E) (Y : Finset E → a) : Prop :=
  ∀ p : a, ∀ P ∈ parabolics R a, posSet R p.val ⊆ P →
    ∀ Q ∈ parabolics R a, ⟪p, Y Q⟫ ≤ ⟪p, Y P⟫

namespace SupportsChambers
variable {Y : Finset E → a}

theorem of_positive (hr : IsRootSet R) (ha : IsLeviSpace R a)
    (hy : IsPositiveOrthogonalSet R a Y) : SupportsChambers R a Y :=
  fun p _ hp hs _ hq => WeightProjection.inner_le_of_posSet_subset hr ha hy p.property hp hs hq

private theorem pairing_eq (hy : SupportsChambers R a Y)
    {P Q : Finset E} (hp : P ∈ parabolics R a) (hq : Q ∈ parabolics R a)
    (p : a) (hl : posSet R p.val ⊆ P) (hr : posSet R p.val ⊆ Q) :
    ⟪p, Y P - Y Q⟫ = 0 := by
  rw [inner_sub_right, sub_eq_zero]
  exact le_antisymm (hy p Q hq hr P hp) (hy p P hp hl Q hq)

private theorem orthogonal (hy : SupportsChambers R a Y)
    {P Q : Finset E} (hp : P ∈ parabolics R a) (hq : Q ∈ parabolics R a)
    {v : a} (W : ChamberWall R a P Q v) : Y P - Y Q ∈ ℝ ∙ v := by
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {v}), Submodule.mem_orthogonal]
  intro x hx
  have hx' := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
  obtain ⟨t, ht, hs⟩ := exists_pos_perturbation R W.point.val x.val
  have hsub : posSet R (W.point + t • x : a).val ⊆ posSet R W.point.val := by
    intro r hr
    obtain ⟨hr, h⟩ := mem_posSet_iff.mp hr
    change 0 < ⟪r, W.point.val + t • x.val⟫ at h
    refine mem_posSet_iff.mpr ⟨hr, ?_⟩
    rcases lt_trichotomy ⟪r, W.point.val⟫ 0 with hn | hz | hp'
    · exact False.elim (not_lt_of_ge h.le ((hs r hr).2 hn))
    · obtain ⟨s, he⟩ := (W.zero r hr).mp hz
      rw [inner_add_right, real_inner_smul_right, hz, ← inner_restrictedRoot_subtype,
        he, real_inner_smul_left, hx'] at h
      simp at h
    · exact hp'
  have he := hy.pairing_eq hp hq (W.point + t • x) (hsub.trans W.left) (hsub.trans W.right)
  rw [inner_add_left, hy.pairing_eq hp hq W.point W.left W.right, zero_add,
    real_inner_smul_left] at he
  exact (mul_eq_zero.mp he).resolve_left ht.ne'

theorem positive (hy : SupportsChambers R a Y) : IsPositiveOrthogonalSet R a Y := by
  classical
  intro P hp Q hq v hv
  obtain ⟨W⟩ := ChamberWall.nonempty hp hq hv
  obtain ⟨t, ht⟩ := mem_span_singleton.mp (hy.orthogonal hp hq W)
  refine ⟨t, ?_, ht.symm⟩
  obtain ⟨p, hreg, he⟩ := mem_parabolics_iff.mp hp
  let x : a := ⟨p, hreg.1⟩
  have hx : 0 < ⟪x, v⟫ := by
    rw [real_inner_comm]
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hv.1).1
    rw [inner_restrictedRoot_subtype]
    rw [he] at hr
    exact (mem_posSet_iff.mp hr).2
  apply nonneg_of_mul_nonneg_left _ hx
  rw [← real_inner_smul_right, ht, inner_sub_right]
  exact sub_nonneg.mpr (hy x P hp he.ge Q hq)

end SupportsChambers

/-- Directions in `a` give directions in `b`, and heights in `b` return
by the adjoint map. Each chamber of `a` selects a chamber of `b` whose
closure contains the image of the first chamber. -/
structure ChamberRestriction (R : Finset E) (a : Submodule ℝ E)
    (S : Finset E') (b : Submodule ℝ E') where
  incl : a →ₗ[ℝ] b
  project : b →ₗ[ℝ] a
  pairing (x : a) (y : b) : ⟪x, project y⟫ = ⟪incl x, y⟫
  chamber : Finset E → Finset E'
  mem (P : Finset E) : P ∈ parabolics R a → chamber P ∈ parabolics S b
  above (x : a) (P : Finset E) : P ∈ parabolics R a → posSet R x.val ⊆ P →
    posSet S (incl x).val ⊆ chamber P

namespace ChamberRestriction
variable (C : ChamberRestriction R a S b)

/-- The scale allows the residue degree of a place in global height units. -/
def heights (d : ℝ) (Y : Finset E' → b) (P : Finset E) : a :=
  d • C.project (Y (C.chamber P))

theorem maximizes {Y : Finset E' → b} (hy : SupportsChambers S b Y)
    (x : a) {P : Finset E} (hp : P ∈ parabolics R a) (hx : posSet R x.val ⊆ P)
    {Q : Finset E'} (hq : Q ∈ parabolics S b) :
    ⟪x, C.project (Y Q)⟫ ≤ ⟪x, C.project (Y (C.chamber P))⟫ := by
  rw [C.pairing, C.pairing]
  exact hy _ _ (C.mem P hp) (C.above x P hp hx) _ hq

theorem positive (hs : IsRootSet S) (hb : IsLeviSpace S b)
    {Y : Finset E' → b} (hy : IsPositiveOrthogonalSet S b Y) {d : ℝ} (hd : 0 ≤ d) :
    IsPositiveOrthogonalSet R a (C.heights d Y) := by
  apply SupportsChambers.positive
  intro p P hp h Q hq
  simp only [heights, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left
    (C.maximizes (SupportsChambers.of_positive hs hb hy) p hp h (C.mem Q hq)) hd

end ChamberRestriction
end Langlands.Endoscopy.Weighted
