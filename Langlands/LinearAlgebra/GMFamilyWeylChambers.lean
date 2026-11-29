import Langlands.LinearAlgebra.GMFamilySimpleRootFaces
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitStatement

/-! # The chambers of a standard Levi space and the Weyl elements realizing them

Let `R` be a root set in a Euclidean space `E`, `h₀` a point at which no root vanishes, and
`B = positiveSimpleRoots R h₀`. Let a group `W` act on `E` by isometries preserving `R`, such
that `w x = x` whenever `x` and `w x` lie in the closed chamber `C̄` of `h₀`, every point has a
translate in `C̄` (together: `C̄` is a fundamental domain for `W`), and `⟪w H, z⟫ ≤ ⟪H, z⟫` for
`H, z ∈ C̄`; for the Weyl group of `R` these are the facts of
`Langlands.LinearAlgebra.GMFamilyCoxeterChambers`.

For a set `J ⊆ B` of simple roots, `a_J = (span J)ᗮ` is the standard Levi space of `J`. An element
`w ∈ W` *realizes* `J → S` (`IsSimpleRootRealization`) if `w J ⊆ S` and `w⁻¹ S ⊆ J`, where
`S ⊆ B`. Then `w⁻¹` carries the open face of type `S` of `C̄` (the positive chamber
`a_S^+` of `a_S`) onto a chamber of `a_J`, and this describes all chambers of `a_J` (Arthur 1982,
§§1–2; Bourbaki, *Lie groups and Lie algebras*, Ch. V, §1 and Ch. VI, §1.5–1.7):

* `isRegular_inv_apply`, `posSet_inv_apply_eq`: the points `w⁻¹ x`, `x` on the face of type
  `S`, are regular in `a_J` and have the same positive roots;
* `exists_realization_of_isRegular`: every regular point of `a_J` is of this form;
* `realization_unique`: two realizations with a common chamber have the same `S` and agree on
  `a_S`;
* `mem_simpleRoots_iff`, `eq_of_starProjection_eq`: the simple roots of the chamber are the
  vectors `w⁻¹(b_S)`, `b ∈ B ∖ S`, with `b_S` the projection of `b` to `a_S`, and distinct `b`
  give distinct vectors;
* `apply_inv_apply_eq_of_isAdjacentAlong`: if the chamber of `w` and that of `w₂` lie on the
  same side of every root hyperplane other than that of `v = w⁻¹(b_S)` (as for chambers adjacent
  along `v`, with `v` simple in the chamber of `w` and `-v` in that of `w₂`), then `w₂ w⁻¹` fixes
  the wall `a_{S ∪ {b}}` pointwise;
* `exists_positiveOrthogonalSet`: for `H ∈ C̄` the points `Y = w⁻¹(H_S)`, `H_S` the projection
  of `H` to `a_S`, form a positive `(G, M_J)`-orthogonal set with `‖Y‖ ≤ ‖H‖`, and
  `inner_le_inner_inv_apply_starProjection` gives `⟪b, H⟫ ≤ ⟪w⁻¹(b_S), Y⟫` for `b ∈ B ∖ S`.
  These points are unshifted (no affine shift by `T_0` as in Arthur 1982, p.1295), and the
  inequality is the pointwise estimate underlying Lapid 2011, §7, (15), p.326, not the uniform
  cone bound (15) itself. -/

noncomputable section

open scoped RealInnerProductSpace
open Submodule Classical

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : Finset E} {h₀ : E} {W : Type*} [Group W] {act : W →* (E ≃ₗᵢ[ℝ] E)}

/-- `w` realizes `J → S`: it carries `J` into `S`, and `w⁻¹` carries `S` into `J`. -/
def IsSimpleRootRealization (act : W →* (E ≃ₗᵢ[ℝ] E)) (w : W) (J S : Set E) : Prop :=
  (∀ b ∈ J, act w b ∈ S) ∧ ∀ b ∈ S, act w⁻¹ b ∈ J

section Action

theorem act_inv_apply (w : W) (e : E) : act w⁻¹ e = (act w).symm e := by
  rw [map_inv, LinearIsometryEquiv.coe_inv]

theorem act_inv_apply_apply (w : W) (e : E) : act w⁻¹ (act w e) = e := by
  rw [act_inv_apply, LinearIsometryEquiv.symm_apply_apply]

theorem act_apply_inv_apply (w : W) (e : E) : act w (act w⁻¹ e) = e := by
  rw [act_inv_apply, LinearIsometryEquiv.apply_symm_apply]

theorem act_mul_apply (w w' : W) (e : E) : act (w * w') e = act w (act w' e) := by
  rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]

theorem inner_act_inv_left (w : W) (x y : E) : ⟪act w⁻¹ x, y⟫ = ⟪x, act w y⟫ := by
  rw [← LinearIsometryEquiv.inner_map_map (act w), act_apply_inv_apply]

theorem inner_act_inv_right (w : W) (x y : E) : ⟪x, act w⁻¹ y⟫ = ⟪act w x, y⟫ := by
  rw [← LinearIsometryEquiv.inner_map_map (act w), act_apply_inv_apply]

theorem act_mem_rootSet_iff (hRW : ∀ (w : W), ∀ β ∈ R, act w β ∈ R) (w : W) (β : E) :
    act w β ∈ R ↔ β ∈ R :=
  ⟨fun h => act_inv_apply_apply (act := act) w β ▸ hRW w⁻¹ _ h, hRW w β⟩

theorem act_mem_posSet_iff (hRW : ∀ (w : W), ∀ β ∈ R, act w β ∈ R) (w : W) (β h : E) :
    act w β ∈ posSet R h ↔ β ∈ posSet R (act w⁻¹ h) := by
  rw [mem_posSet_iff, mem_posSet_iff, act_mem_rootSet_iff hRW, inner_act_inv_right]

theorem act_mem_positiveSimpleRoots_iff (hRW : ∀ (w : W), ∀ β ∈ R, act w β ∈ R) (w : W)
    (β h : E) : act w β ∈ positiveSimpleRoots R h ↔ β ∈ positiveSimpleRoots R (act w⁻¹ h) := by
  unfold positiveSimpleRoots
  rw [Finset.mem_filter, Finset.mem_filter, act_mem_posSet_iff hRW]
  refine and_congr_right fun _ => not_congr ⟨?_, ?_⟩
  · rintro ⟨p, hp, q, hq, hpq⟩
    refine ⟨act w⁻¹ p, ?_, act w⁻¹ q, ?_, ?_⟩
    · rw [← act_mem_posSet_iff hRW, act_apply_inv_apply]
      exact hp
    · rw [← act_mem_posSet_iff hRW, act_apply_inv_apply]
      exact hq
    · rw [← map_add, ← hpq, act_inv_apply_apply]
  · rintro ⟨p, hp, q, hq, hpq⟩
    refine ⟨act w p, (act_mem_posSet_iff hRW w p h).mpr hp, act w q,
      (act_mem_posSet_iff hRW w q h).mpr hq, ?_⟩
    rw [← map_add, ← hpq]

/-- An isometry carrying `S₁` into `S₂` carries `span S₁` into `span S₂`. -/
theorem apply_mem_span_of_forall (u : E ≃ₗᵢ[ℝ] E) {S₁ S₂ : Set E} (hu : ∀ b ∈ S₁, u b ∈ S₂)
    {e : E} (he : e ∈ span ℝ S₁) : u e ∈ span ℝ S₂ := by
  have h : span ℝ S₁ ≤ (span ℝ S₂).comap (u.toLinearEquiv : E →ₗ[ℝ] E) :=
    span_le.mpr fun b hb => subset_span (hu b hb)
  exact h he

end Action

section Realization

variable {w : W} {J S : Set E}

theorem IsSimpleRootRealization.apply_mem_span (hw : IsSimpleRootRealization act w J S) {e : E}
    (he : e ∈ span ℝ J) : act w e ∈ span ℝ S :=
  apply_mem_span_of_forall (act w) hw.1 he

theorem IsSimpleRootRealization.inv_apply_mem_span (hw : IsSimpleRootRealization act w J S)
    {e : E} (he : e ∈ span ℝ S) : act w⁻¹ e ∈ span ℝ J :=
  apply_mem_span_of_forall (act w⁻¹) hw.2 he

theorem IsSimpleRootRealization.apply_mem_orthogonal (hw : IsSimpleRootRealization act w J S)
    {z : E} (hz : z ∈ (span ℝ J)ᗮ) : act w z ∈ (span ℝ S)ᗮ := by
  refine mem_orthogonal_span_iff.mpr fun b hb => ?_
  rw [← inner_act_inv_left]
  exact mem_orthogonal_span_iff.mp hz _ (hw.2 b hb)

theorem IsSimpleRootRealization.inv_apply_mem_orthogonal
    (hw : IsSimpleRootRealization act w J S) {z : E} (hz : z ∈ (span ℝ S)ᗮ) :
    act w⁻¹ z ∈ (span ℝ J)ᗮ := by
  refine mem_orthogonal_span_iff.mpr fun b hb => ?_
  rw [inner_act_inv_right]
  exact mem_orthogonal_span_iff.mp hz _ (hw.1 b hb)

variable [FiniteDimensional ℝ E]

/-- `w⁻¹` intertwines the orthogonal projections onto `a_S` and `a_J`. -/
theorem IsSimpleRootRealization.starProjection_inv_apply (hw : IsSimpleRootRealization act w J S)
    (e : E) : (span ℝ J)ᗮ.starProjection (act w⁻¹ e) =
      act w⁻¹ ((span ℝ S)ᗮ.starProjection e) := by
  refine eq_starProjection_of_mem_orthogonal
    (hw.inv_apply_mem_orthogonal (starProjection_apply_mem _ e)) ?_
  rw [← map_sub]
  have h₁ : e - (span ℝ S)ᗮ.starProjection e ∈ span ℝ S := by
    have := sub_starProjection_mem_orthogonal (K := (span ℝ S)ᗮ) e
    rwa [orthogonal_orthogonal] at this
  exact le_orthogonal_orthogonal _ (hw.inv_apply_mem_span h₁)

end Realization

section Chambers

variable [FiniteDimensional ℝ E]

/-- The standard Levi space `(span J)ᗮ` of a set of simple roots is a Levi space. -/
theorem isLeviSpace_orthogonal_span (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0)
    {J : Set E} (hJ : J ⊆ positiveSimpleRoots R h₀) : IsLeviSpace R (span ℝ J)ᗮ := by
  obtain ⟨x, hx⟩ := exists_isSimpleFacePoint hR hh₀ hJ
  refine ⟨x, ?_⟩
  rw [leviSpaceOf_eq_orthogonal_span_active hR hh₀ (isSimpleFacePoint_mem_chamberClosure hx)]
  congr 2
  ext b
  simp only [Finset.coe_filter, Set.mem_ofPred_eq]
  constructor
  · intro hb
    exact ⟨hJ hb, hx.1 b hb⟩
  · rintro ⟨hb, hb0⟩
    by_contra hbJ
    exact (hx.2 b hb hbJ).ne' hb0

variable (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0)
  (hRW : ∀ (w : W), ∀ β ∈ R, act w β ∈ R)

include hR hh₀ hRW in
/-- The points `w⁻¹ x`, `x` on the face of type `S`, are regular in `a_J`. -/
theorem isRegular_inv_apply {w : W} {J S : Set E} (hw : IsSimpleRootRealization act w J S)
    {x : E} (hx : IsSimpleFacePoint R h₀ S x) : IsRegular R (span ℝ J)ᗮ (act w⁻¹ x) := by
  refine ⟨hw.inv_apply_mem_orthogonal (mem_orthogonal_span_iff.mpr hx.1), fun α hα hne h0 => ?_⟩
  rw [inner_act_inv_right] at h0
  have hs := (inner_eq_zero_iff_of_isSimpleFacePoint hR hh₀ hx (hRW w α hα)).mp h0
  have hαJ : α ∈ span ℝ J := act_inv_apply_apply (act := act) w α ▸ hw.inv_apply_mem_span hs
  exact hne (restrictedRoot_eq_zero_iff.mpr (le_orthogonal_orthogonal _ hαJ))

omit [FiniteDimensional ℝ E] in
include hR hh₀ hRW in
/-- All points `w⁻¹ x`, `x` on the face of type `S`, have the same positive roots. -/
theorem posSet_inv_apply_eq (w : W) {S : Set E} {x x' : E} (hx : IsSimpleFacePoint R h₀ S x)
    (hx' : IsSimpleFacePoint R h₀ S x') : posSet R (act w⁻¹ x) = posSet R (act w⁻¹ x') := by
  ext β
  rw [mem_posSet_iff, mem_posSet_iff, inner_act_inv_right, inner_act_inv_right]
  refine and_congr_right fun hβ => ?_
  rw [inner_pos_iff_of_isSimpleFacePoint hR hh₀ hx (hRW w β hβ),
    inner_pos_iff_of_isSimpleFacePoint hR hh₀ hx' (hRW w β hβ)]

include hR hh₀ in
/-- Two simple roots outside `S` with the same projection to `a_S` are equal. -/
theorem eq_of_starProjection_eq {S : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) {b b' : E}
    (hb : b ∈ positiveSimpleRoots R h₀) (hb' : b' ∈ positiveSimpleRoots R h₀) (hbS : b ∉ S)
    (h : (span ℝ S)ᗮ.starProjection b = (span ℝ S)ᗮ.starProjection b') : b = b' := by
  have hsub : b - b' ∈ span ℝ S := by
    have h0 : (span ℝ S)ᗮ.starProjection (b - b') = 0 := by rw [map_sub, h, sub_self]
    rw [starProjection_apply_eq_zero_iff, orthogonal_orthogonal] at h0
    exact h0
  have hins : insert b' S ⊆ positiveSimpleRoots R h₀ := Set.insert_subset hb' hS
  have hmem : b ∈ span ℝ (insert b' S) :=
    mem_span_insert.mpr ⟨1, b - b', hsub, by rw [one_smul, add_sub_cancel]⟩
  rcases mem_of_mem_span_positiveSimpleRoots hR hh₀ hins hb hmem with h | h
  · exact h
  · exact absurd h hbS

omit [FiniteDimensional ℝ E] in
/-- A simple root lies in the root set. -/
theorem mem_of_mem_positiveSimpleRoots {b : E} (hb : b ∈ positiveSimpleRoots R h₀) : b ∈ R :=
  (mem_posSet_iff.mp (Finset.mem_filter.mp hb).1).1

omit [FiniteDimensional ℝ E] in
/-- A simple root lies in `posSet R h₀`. -/
theorem mem_posSet_of_mem_positiveSimpleRoots {b : E} (hb : b ∈ positiveSimpleRoots R h₀) :
    b ∈ posSet R h₀ :=
  (Finset.mem_filter.mp hb).1

omit [FiniteDimensional ℝ E] in
/-- On a face point of type `S`, a simple root vanishes exactly when it lies in `S`. -/
theorem inner_eq_zero_iff_mem_of_isSimpleFacePoint {S : Set E} {x : E}
    (hx : IsSimpleFacePoint R h₀ S x) {b : E} (hb : b ∈ positiveSimpleRoots R h₀) :
    ⟪b, x⟫ = 0 ↔ b ∈ S := by
  refine ⟨fun h0 => ?_, fun hbS => hx.1 b hbS⟩
  by_contra hbS
  exact (hx.2 b hb hbS).ne' h0

include hR hh₀ hRW in
/-- **Every regular point of `a_J` lies in a chamber `w⁻¹(a_S^+)`.** For a regular point `h` of
`a_J = (span J)ᗮ` there are `w` and `S ⊆ B` such that `w` realizes `J → S` and `w h` lies on the
open face of type `S` of the closed chamber. -/
theorem exists_realization_of_isRegular
    (hdom : ∀ y : E, ∃ w : W, act w y ∈ chamberClosure R h₀) {J : Set E}
    (hJ : J ⊆ positiveSimpleRoots R h₀) {h : E} (hh : IsRegular R (span ℝ J)ᗮ h) :
    ∃ (w : W) (S : Set E), S ⊆ positiveSimpleRoots R h₀ ∧ IsSimpleRootRealization act w J S ∧
      IsSimpleFacePoint R h₀ S (act w h) := by
  obtain ⟨t, ht, hpert⟩ := exists_pos_perturbation R h h₀
  set y := h + t • h₀ with hy
  have hhJ : ∀ b ∈ J, ⟪b, h⟫ = 0 := mem_orthogonal_span_iff.mp hh.1
  -- the roots vanishing at `h` are those of `span J`
  have hspanJ : ∀ β ∈ R, β ∈ span ℝ J ↔ ⟪β, h⟫ = 0 := by
    intro β hβ
    refine ⟨fun hs => inner_eq_zero_of_mem_span hhJ hs, fun h0 => ?_⟩
    by_contra hs
    refine hh.2 β hβ ?_ h0
    rw [Ne, restrictedRoot_eq_zero_iff, orthogonal_orthogonal]
    exact hs
  have hyR : ∀ β ∈ R, ⟪β, h⟫ = 0 → ⟪β, y⟫ = t * ⟪β, h₀⟫ := by
    intro β _ h0
    rw [hy, inner_add_right, h0, real_inner_smul_right, zero_add]
  obtain ⟨w, hw⟩ := hdom y
  set z := act w h with hz
  have hinner : ∀ β, ⟪act w β, z⟫ = ⟪β, h⟫ := fun β => LinearIsometryEquiv.inner_map_map _ _ _
  have hinnery : ∀ β, ⟪act w β, act w y⟫ = ⟪β, y⟫ := fun β =>
    LinearIsometryEquiv.inner_map_map _ _ _
  -- `z` lies in the closed chamber
  have hzC : ∀ β ∈ posSet R h₀, 0 ≤ ⟪β, z⟫ := by
    intro β hβ
    have hβR := (mem_posSet_iff.mp hβ).1
    rw [← act_apply_inv_apply (act := act) w β, hinner]
    refine le_of_not_gt fun hneg => ?_
    have h1 := (hpert _ (hRW w⁻¹ β hβR)).2 hneg
    rw [← hinnery, act_apply_inv_apply] at h1
    exact absurd (hw β hβ) (not_le.mpr h1)
  let S : Set E := {b | b ∈ positiveSimpleRoots R h₀ ∧ ⟪b, z⟫ = 0}
  have hS : S ⊆ positiveSimpleRoots R h₀ := fun b hb => hb.1
  have hface : IsSimpleFacePoint R h₀ S z := by
    refine ⟨fun b hb => hb.2, fun b hb hbS => ?_⟩
    rcases (hzC b (mem_posSet_of_mem_positiveSimpleRoots hb)).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ⟨hb, h1.symm⟩ hbS
  have hspan : ∀ β ∈ R, β ∈ span ℝ J ↔ act w β ∈ span ℝ S := by
    intro β hβ
    rw [hspanJ β hβ, ← inner_eq_zero_iff_of_isSimpleFacePoint hR hh₀ hface (hRW w β hβ),
      hinner]
  have hpos : ∀ β ∈ posSet R h₀, β ∈ span ℝ J → act w β ∈ posSet R h₀ := by
    intro β hβ hβJ
    obtain ⟨hβR, hβ0⟩ := mem_posSet_iff.mp hβ
    have hy0 : 0 < ⟪act w β, act w y⟫ := by
      rw [hinnery, hyR β hβR ((hspanJ β hβR).mp hβJ)]
      exact mul_pos ht hβ0
    rcases mem_posSet_or_neg_mem_posSet hR hh₀ (hRW w β hβR) with h1 | h1
    · exact h1
    · have := hw _ h1
      rw [inner_neg_left] at this
      linarith
  refine ⟨w, S, hS, ⟨fun b hb => ?_, fun b hb => ?_⟩, hface⟩
  · exact apply_mem_of_mem_span_iff hR hh₀ (act w) (fun β hβ => by
      rw [← act_inv_apply]; exact hRW w⁻¹ β hβ) hS hspan hpos (hJ hb) (subset_span hb)
  · have hsymm : ∀ β, (act w⁻¹).symm β = act w β := fun β => by
      rw [← act_inv_apply, inv_inv]
    refine apply_mem_of_mem_span_iff hR hh₀ (act w⁻¹) (fun β hβ => by
      rw [hsymm]; exact hRW w β hβ) hJ (fun β hβ => ?_) (fun β hβ hβS => ?_) hb.1
      (subset_span hb)
    · have := hspan (act w⁻¹ β) (hRW w⁻¹ β hβ)
      rw [act_apply_inv_apply] at this
      exact this.symm
    · obtain ⟨hβR, hβ0⟩ := mem_posSet_iff.mp hβ
      have hγR := hRW w⁻¹ β hβR
      have hγJ : act w⁻¹ β ∈ span ℝ J := by
        rw [hspan _ hγR, act_apply_inv_apply]
        exact hβS
      rcases mem_posSet_or_neg_mem_posSet hR hh₀ hγR with h1 | h1
      · exact h1
      · have h2 := hpos _ h1 (neg_mem hγJ)
        rw [map_neg, act_apply_inv_apply, mem_posSet_iff, inner_neg_left] at h2
        linarith [h2.2]

omit [FiniteDimensional ℝ E] in
include hR hh₀ hRW in
/-- **Uniqueness of the realization of a chamber.** If the chambers of two realizations
`w : J → S` and `w' : J → S'` have the same positive roots, then `S = S'` and `w⁻¹ = w'⁻¹` on
`a_S`. -/
theorem realization_unique
    (hKF : ∀ (w : W) (x : E), x ∈ chamberClosure R h₀ → act w x ∈ chamberClosure R h₀ →
      act w x = x)
    {S S' : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) (hS' : S' ⊆ positiveSimpleRoots R h₀)
    {w w' : W} {x x' : E} (hx : IsSimpleFacePoint R h₀ S x)
    (hx' : IsSimpleFacePoint R h₀ S' x')
    (hpos : posSet R (act w⁻¹ x) = posSet R (act w'⁻¹ x')) :
    S = S' ∧ ∀ z ∈ (span ℝ S)ᗮ, act w⁻¹ z = act w'⁻¹ z := by
  have hC' := isSimpleFacePoint_mem_chamberClosure hx'
  have hfix : ∀ x₁, IsSimpleFacePoint R h₀ S x₁ → act w⁻¹ x₁ = act w'⁻¹ x₁ := by
    intro x₁ hx₁
    have hpos₁ : posSet R (act w⁻¹ x₁) = posSet R (act w'⁻¹ x') :=
      (posSet_inv_apply_eq hR hh₀ hRW w hx₁ hx).trans hpos
    have hq : act (w' * w⁻¹) x₁ ∈ chamberClosure R h₀ := by
      intro β hβ
      obtain ⟨hβR, _⟩ := mem_posSet_iff.mp hβ
      rw [act_mul_apply, ← inner_act_inv_left]
      refine le_of_not_gt fun hneg => ?_
      have hγ : -act w'⁻¹ β ∈ posSet R (act w⁻¹ x₁) :=
        mem_posSet_iff.mpr ⟨neg_mem_rootSet hR (hRW _ _ hβR), by rw [inner_neg_left]; linarith⟩
      rw [hpos₁, mem_posSet_iff, inner_act_inv_right, map_neg, act_apply_inv_apply,
        inner_neg_left] at hγ
      linarith [hC' β hβ, hγ.2]
    have := hKF _ _ (isSimpleFacePoint_mem_chamberClosure hx₁) hq
    rw [act_mul_apply] at this
    calc act w⁻¹ x₁ = act w'⁻¹ (act w' (act w⁻¹ x₁)) := (act_inv_apply_apply w' _).symm
      _ = act w'⁻¹ x₁ := by rw [this]
  have hzS : ∀ z ∈ (span ℝ S)ᗮ, act w⁻¹ z = act w'⁻¹ z := fun z hz =>
    eq_of_eq_on_isSimpleFacePoint (act w⁻¹).toLinearEquiv.toLinearMap
      (act w'⁻¹).toLinearEquiv.toLinearMap hx hfix (mem_orthogonal_span_iff.mp hz)
  refine ⟨?_, hzS⟩
  -- the points `x` and `x'` have the same positive roots
  have hxx : ∀ β, β ∈ posSet R x ↔ β ∈ posSet R x' := by
    intro β
    have e1 := act_mem_posSet_iff hRW w'⁻¹ β (act w'⁻¹ x)
    have e2 := act_mem_posSet_iff hRW w'⁻¹ β (act w'⁻¹ x')
    rw [inv_inv, act_apply_inv_apply] at e1 e2
    rw [← e1, ← e2, ← hfix x hx, hpos]
  have key : ∀ {S₁ S₂ : Set E} {x₁ x₂ : E}, S₁ ⊆ positiveSimpleRoots R h₀ →
      IsSimpleFacePoint R h₀ S₁ x₁ → IsSimpleFacePoint R h₀ S₂ x₂ →
      (∀ β, β ∈ posSet R x₁ ↔ β ∈ posSet R x₂) → S₁ ⊆ S₂ := by
    intro S₁ S₂ x₁ x₂ hS₁ hx₁ hx₂ hxx b hb
    have hbB := hS₁ hb
    by_contra hb'
    have h1 : b ∈ posSet R x₂ :=
      mem_posSet_iff.mpr ⟨mem_of_mem_positiveSimpleRoots hbB, hx₂.2 b hbB hb'⟩
    rw [← hxx, mem_posSet_iff, hx₁.1 b hb] at h1
    exact lt_irrefl _ h1.2
  exact Set.Subset.antisymm (key hS hx hx' hxx) (key hS' hx' hx fun β => (hxx β).symm)

include hR hh₀ hRW in
/-- **The simple roots of a chamber.** The simple roots of the chamber of `a_J` containing
`w⁻¹ x`, `x` on the face of type `S`, are the vectors `w⁻¹(b_S)`, `b ∈ B ∖ S`, where `b_S` is the
orthogonal projection of `b` to `a_S`. -/
theorem mem_simpleRoots_iff {J S : Set E} (hJ : J ⊆ positiveSimpleRoots R h₀) {w : W}
    (hw : IsSimpleRootRealization act w J S) {x : E} (hx : IsSimpleFacePoint R h₀ S x)
    {a : Submodule ℝ E} (ha : a = (span ℝ J)ᗮ) (v : a) :
    v ∈ simpleRoots a (posSet R (act w⁻¹ x)) ↔ ∃ b ∈ positiveSimpleRoots R h₀, b ∉ S ∧
      (v : E) = act w⁻¹ ((span ℝ S)ᗮ.starProjection b) := by
  subst ha
  have hh : ∀ β ∈ R, ⟪β, act w⁻¹ h₀⟫ ≠ 0 := fun β hβ => by
    rw [inner_act_inv_right]
    exact hh₀ _ (hRW w β hβ)
  have hp : act w⁻¹ x ∈ chamberClosure R (act w⁻¹ h₀) := by
    intro β hβ
    rw [inner_act_inv_right]
    exact isSimpleFacePoint_mem_chamberClosure hx _ ((act_mem_posSet_iff hRW w β h₀).mpr hβ)
  have hlevi : (span ℝ J)ᗮ = leviSpaceOf R (act w⁻¹ x) :=
    (leviSpaceOf_eq_of_isRegular (isLeviSpace_orthogonal_span hR hh₀ hJ)
      (isRegular_inv_apply hR hh₀ hRW hw hx)).symm
  rw [simpleRoots_posSet_eq_image hR hh hp hlevi, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Finset.mem_filter] at hy
    refine ⟨act w y, (act_mem_positiveSimpleRoots_iff hRW w y h₀).mpr hy.1, fun hS => hy.2 ?_,
      ?_⟩
    · rw [inner_act_inv_right]
      exact hx.1 _ hS
    · change (span ℝ J)ᗮ.starProjection y = _
      rw [← hw.starProjection_inv_apply, act_inv_apply_apply]
  · rintro ⟨b, hb, hbS, hv⟩
    refine ⟨act w⁻¹ b, Finset.mem_filter.mpr ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · rw [← act_mem_positiveSimpleRoots_iff hRW, act_apply_inv_apply]
      exact hb
    · rw [inner_act_inv_right, act_apply_inv_apply]
      exact (hx.2 b hb hbS).ne'
    · change (span ℝ J)ᗮ.starProjection (act w⁻¹ b) = _
      rw [hw.starProjection_inv_apply, hv]

include hR hh₀ hRW in
/-- **The elementary symmetry fixes the wall.** Let `w : J → S` and `w₂` be realizations, and
suppose the chambers of `w⁻¹ x` and `w₂⁻¹ x₂` lie on the same side of every root hyperplane of
`a_J` other than that of `v = w⁻¹(b_S)`. Then `w₂ w⁻¹` fixes the wall `a_{S ∪ {b}}` of `a_S`
pointwise. -/
theorem apply_inv_apply_eq_of_isAdjacentAlong
    (hKF : ∀ (w : W) (x : E), x ∈ chamberClosure R h₀ → act w x ∈ chamberClosure R h₀ →
      act w x = x)
    {J S : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) {w w₂ : W}
    (hw : IsSimpleRootRealization act w J S) {x x₂ : E} (hx : IsSimpleFacePoint R h₀ S x)
    (hx₂ : x₂ ∈ chamberClosure R h₀) {a : Submodule ℝ E} (ha : a = (span ℝ J)ᗮ) {v : a}
    (hadj : ∀ α ∈ R, (∀ t : ℝ, restrictedRoot a α ≠ t • v) →
      (α ∈ posSet R (act w⁻¹ x) ↔ α ∈ posSet R (act w₂⁻¹ x₂)))
    {b : E} (hb : b ∈ positiveSimpleRoots R h₀)
    (hv : (v : E) = act w⁻¹ ((span ℝ S)ᗮ.starProjection b)) :
    ∀ z ∈ (span ℝ (insert b S))ᗮ, act w₂ (act w⁻¹ z) = z := by
  subst ha
  have hins : insert b S ⊆ positiveSimpleRoots R h₀ := Set.insert_subset hb hS
  have hxC := isSimpleFacePoint_mem_chamberClosure hx
  have hq : ∀ q, IsSimpleFacePoint R h₀ (insert b S) q → act (w₂ * w⁻¹) q = q := by
    intro q hq
    have hqC := isSimpleFacePoint_mem_chamberClosure hq
    have hqS : ∀ b' ∈ S, ⟪b', q⟫ = 0 := fun b' hb' => hq.1 b' (Set.mem_insert_of_mem _ hb')
    refine hKF _ _ hqC fun β hβ => ?_
    obtain ⟨hβR, _⟩ := mem_posSet_iff.mp hβ
    have hγR : act w₂⁻¹ β ∈ R := hRW _ _ hβR
    rw [act_mul_apply, ← inner_act_inv_left]
    by_cases ht : ∃ t : ℝ, restrictedRoot (span ℝ J)ᗮ (act w₂⁻¹ β) = t • v
    · obtain ⟨t, ht⟩ := ht
      have hqa : act w⁻¹ q ∈ (span ℝ J)ᗮ :=
        hw.inv_apply_mem_orthogonal (mem_orthogonal_span_iff.mpr hqS)
      have hqS' : q ∈ (span ℝ S)ᗮ := mem_orthogonal_span_iff.mpr hqS
      have hbq : ⟪(span ℝ S)ᗮ.starProjection b, q⟫ = ⟪b, q⟫ :=
        inner_restrictedRoot (a := (span ℝ S)ᗮ) hqS'
      have h1 : ⟪act w₂⁻¹ β, act w⁻¹ q⟫ = 0 := by
        rw [← inner_restrictedRoot hqa, ht, Submodule.coe_smul, real_inner_smul_left, hv,
          LinearIsometryEquiv.inner_map_map, hbq, hq.1 b (Set.mem_insert _ _), mul_zero]
      rw [h1]
    · have hnot : ∀ t : ℝ, restrictedRoot (span ℝ J)ᗮ (-act w₂⁻¹ β) ≠ t • v := by
        intro t h
        refine ht ⟨-t, ?_⟩
        have hneg : restrictedRoot (span ℝ J)ᗮ (-act w₂⁻¹ β) =
            -restrictedRoot (span ℝ J)ᗮ (act w₂⁻¹ β) := by
          unfold restrictedRoot
          exact map_neg _ _
        rw [hneg] at h
        rw [neg_smul, ← h, neg_neg]
      have hiff := hadj _ (neg_mem_rootSet hR hγR) hnot
      have hn₂ : -act w₂⁻¹ β ∉ posSet R (act w₂⁻¹ x₂) := by
        rw [mem_posSet_iff, inner_neg_left, inner_act_inv_right, act_apply_inv_apply]
        intro h
        linarith [hx₂ β hβ, h.2]
      have hx0 : 0 ≤ ⟪act w (act w₂⁻¹ β), x⟫ := by
        rw [← hiff, mem_posSet_iff, inner_neg_left, inner_act_inv_right] at hn₂
        refine le_of_not_gt fun h => hn₂ ⟨neg_mem_rootSet hR hγR, ?_⟩
        linarith
      rw [inner_act_inv_right]
      have hδR : act w (act w₂⁻¹ β) ∈ R := hRW _ _ hγR
      rcases mem_posSet_or_neg_mem_posSet hR hh₀ hδR with h1 | h1
      · exact hqC _ h1
      · have h2 := hxC _ h1
        rw [inner_neg_left] at h2
        have h3 : ⟪act w (act w₂⁻¹ β), x⟫ = 0 := le_antisymm (by linarith) hx0
        rw [inner_eq_zero_iff_of_isSimpleFacePoint hR hh₀ hx hδR] at h3
        rw [inner_eq_zero_of_mem_span hqS h3]
  intro z hz
  obtain ⟨q₀, hq₀⟩ := exists_isSimpleFacePoint hR hh₀ hins
  have := eq_of_eq_on_isSimpleFacePoint (act (w₂ * w⁻¹)).toLinearEquiv.toLinearMap LinearMap.id
    hq₀ (fun y hy => hq y hy) (mem_orthogonal_span_iff.mp hz)
  rw [← act_mul_apply]
  exact this

include hR hh₀ in
/-- **The orthogonal set is positive along a wall.** If `w : J → S` and `w₂ : J → S₂` are
realizations such that `w₂ w⁻¹` fixes the wall `a_{S ∪ {b}}`, `b ∈ B ∖ S`, then for `H` in the
closed chamber `w⁻¹(H_S) − w₂⁻¹(H_{S₂})` is a nonnegative multiple of `w⁻¹(b_S)`. -/
theorem exists_sub_eq_smul
    (hD : ∀ (w : W) (H z : E), H ∈ chamberClosure R h₀ → z ∈ chamberClosure R h₀ →
      ⟪act w H, z⟫ ≤ ⟪H, z⟫)
    {J S S₂ : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) {w w₂ : W}
    (hw : IsSimpleRootRealization act w J S) (hw₂ : IsSimpleRootRealization act w₂ J S₂)
    {b : E} (hb : b ∈ positiveSimpleRoots R h₀) (hbS : b ∉ S)
    (hfix : ∀ z ∈ (span ℝ (insert b S))ᗮ, act w₂ (act w⁻¹ z) = z)
    {H : E} (hH : H ∈ chamberClosure R h₀) :
    ∃ c : ℝ, 0 ≤ c ∧ act w⁻¹ ((span ℝ S)ᗮ.starProjection H) -
      act w₂⁻¹ ((span ℝ S₂)ᗮ.starProjection H) =
        c • act w⁻¹ ((span ℝ S)ᗮ.starProjection b) := by
  have hur : IsSimpleRootRealization act (w₂ * w⁻¹) S S₂ := by
    refine ⟨fun b' hb' => ?_, fun b' hb' => ?_⟩
    · rw [act_mul_apply]
      exact hw₂.1 _ (hw.2 b' hb')
    · rw [mul_inv_rev, inv_inv, act_mul_apply]
      exact hw.1 _ (hw₂.2 b' hb')
  have hw₂' : ∀ e, act w₂⁻¹ e = act w⁻¹ (act (w₂ * w⁻¹)⁻¹ e) := fun e => by
    rw [← act_mul_apply, mul_inv_rev, inv_inv, inv_mul_cancel_left]
  have hdK : H - act (w₂ * w⁻¹)⁻¹ H ∈ span ℝ (insert b S) := by
    rw [← orthogonal_orthogonal (span ℝ (insert b S))]
    refine (Submodule.mem_orthogonal _ _).mpr fun k hk => ?_
    rw [inner_sub_right, inner_act_inv_right, act_mul_apply, hfix k hk, sub_self]
  obtain ⟨c, s, hs, hcs⟩ := mem_span_insert.mp hdK
  have hproj : (span ℝ S)ᗮ.starProjection (H - act (w₂ * w⁻¹)⁻¹ H) =
      c • (span ℝ S)ᗮ.starProjection b := by
    have hs0 : (span ℝ S)ᗮ.starProjection s = 0 := by
      rw [starProjection_apply_eq_zero_iff, orthogonal_orthogonal]
      exact hs
    rw [hcs, map_add, map_smul, hs0, add_zero]
  obtain ⟨q, hq⟩ := exists_isSimpleFacePoint hR hh₀ hS
  have hqC := isSimpleFacePoint_mem_chamberClosure hq
  have h1 : ⟪H - act (w₂ * w⁻¹)⁻¹ H, q⟫ = c * ⟪b, q⟫ := by
    rw [hcs, inner_add_left, real_inner_smul_left, inner_eq_zero_of_mem_span hq.1 hs, add_zero]
  have h2 : 0 ≤ ⟪H - act (w₂ * w⁻¹)⁻¹ H, q⟫ := by
    rw [inner_sub_left]
    linarith [hD (w₂ * w⁻¹)⁻¹ H q hH hqC]
  have hbq := hq.2 b hb hbS
  have hc : 0 ≤ c := by
    rw [h1] at h2
    exact (mul_nonneg_iff_of_pos_right hbq).mp h2
  refine ⟨c, hc, ?_⟩
  rw [hw₂', ← hur.starProjection_inv_apply, ← map_sub, ← map_sub, hproj, map_smul]

include hR hh₀ in
/-- **The unshifted estimate underlying Lapid's (15)** (Lapid 2011, §7, p.326). For `H` in the
closed chamber and `b ∈ B ∖ S`, `⟪b, H⟫ ≤ ⟪w⁻¹(b_S), w⁻¹(H_S)⟫`, with `H_S` the projection of `H`
itself to `a_S`. This is a direct comparison of orthogonal projections: `H - H_S` has nonnegative
coordinates in the obtuse simple roots of `S` (Bourbaki, Ch. V, §3, no. 5, Lemma 6 (i)). -/
theorem inner_le_inner_inv_apply_starProjection {S : Set E}
    (hS : S ⊆ positiveSimpleRoots R h₀) {H : E} (hH : H ∈ chamberClosure R h₀) {b : E}
    (hb : b ∈ positiveSimpleRoots R h₀) (hbS : b ∉ S) (w : W) :
    ⟪b, H⟫ ≤ ⟪act w⁻¹ ((span ℝ S)ᗮ.starProjection b),
      act w⁻¹ ((span ℝ S)ᗮ.starProjection H)⟫ := by
  rw [LinearIsometryEquiv.inner_map_map]
  have hPH : (span ℝ S)ᗮ.starProjection H ∈ (span ℝ S)ᗮ := starProjection_apply_mem _ H
  have he : H - (span ℝ S)ᗮ.starProjection H ∈ span ℝ S := by
    have := sub_starProjection_mem_orthogonal (K := (span ℝ S)ᗮ) H
    rwa [orthogonal_orthogonal] at this
  have hnn : ∀ b' ∈ S, 0 ≤ ⟪b', H - (span ℝ S)ᗮ.starProjection H⟫ := by
    intro b' hb'
    rw [inner_sub_right, mem_orthogonal_span_iff.mp hPH b' hb', sub_zero]
    exact hH b' (mem_posSet_of_mem_positiveSimpleRoots (hS hb'))
  have h1 := inner_nonpos_of_mem_span hR hh₀ hS he hnn hb hbS
  have h2 : ⟪(span ℝ S)ᗮ.starProjection b, (span ℝ S)ᗮ.starProjection H⟫ =
      ⟪b, (span ℝ S)ᗮ.starProjection H⟫ :=
    inner_restrictedRoot (a := (span ℝ S)ᗮ) hPH
  rw [h2]
  rw [inner_sub_right] at h1
  linarith

include hR hh₀ hRW in
/-- **The positive orthogonal set of a point of the closed chamber.** For `H` in the closed
chamber there is a positive `(G, M_J)`-orthogonal set `Y` with `‖Y_Q‖ ≤ ‖H‖`, whose value on the
chamber of `w⁻¹ x` (`w : J → S`, `x` on the face of type `S`) is `w⁻¹(H_S)`. -/
theorem exists_positiveOrthogonalSet
    (hKF : ∀ (w : W) (x : E), x ∈ chamberClosure R h₀ → act w x ∈ chamberClosure R h₀ →
      act w x = x)
    (hdom : ∀ y : E, ∃ w : W, act w y ∈ chamberClosure R h₀)
    (hD : ∀ (w : W) (H z : E), H ∈ chamberClosure R h₀ → z ∈ chamberClosure R h₀ →
      ⟪act w H, z⟫ ≤ ⟪H, z⟫)
    {J : Set E} (hJ : J ⊆ positiveSimpleRoots R h₀) {a : Submodule ℝ E}
    (ha : a = (span ℝ J)ᗮ) {H : E} (hH : H ∈ chamberClosure R h₀) :
    ∃ Y : Finset E → a, IsPositiveOrthogonalSet R a Y ∧ (∀ Q, ‖(Y Q : E)‖ ≤ ‖H‖) ∧
      ∀ (w : W) (S : Set E) (x : E), S ⊆ positiveSimpleRoots R h₀ →
        IsSimpleRootRealization act w J S → IsSimpleFacePoint R h₀ S x →
          (Y (posSet R (act w⁻¹ x)) : E) = act w⁻¹ ((span ℝ S)ᗮ.starProjection H) := by
  subst ha
  let P : W × Set E × E → Prop := fun p => p.2.1 ⊆ positiveSimpleRoots R h₀ ∧
    IsSimpleRootRealization act p.1 J p.2.1 ∧ IsSimpleFacePoint R h₀ p.2.1 p.2.2
  have hmem : ∀ p, P p → act p.1⁻¹ ((span ℝ p.2.1)ᗮ.starProjection H) ∈ (span ℝ J)ᗮ :=
    fun p hp => hp.2.1.inv_apply_mem_orthogonal (starProjection_apply_mem _ H)
  let Y : Finset E → (span ℝ J)ᗮ := fun Q =>
    if hQ : ∃ p, P p ∧ posSet R (act p.1⁻¹ p.2.2) = Q then
      ⟨_, hmem _ hQ.choose_spec.1⟩ else 0
  have hY : ∀ (w : W) (S : Set E) (x : E), S ⊆ positiveSimpleRoots R h₀ →
      IsSimpleRootRealization act w J S → IsSimpleFacePoint R h₀ S x →
        (Y (posSet R (act w⁻¹ x)) : E) = act w⁻¹ ((span ℝ S)ᗮ.starProjection H) := by
    intro w S x hS hw hx
    have hQ : ∃ p, P p ∧ posSet R (act p.1⁻¹ p.2.2) = posSet R (act w⁻¹ x) :=
      ⟨(w, S, x), ⟨hS, hw, hx⟩, rfl⟩
    simp only [Y]
    rw [dite_eq_left_of_eq_true (eq_true hQ)]
    obtain ⟨⟨hS', -, hx'⟩, hpos⟩ := hQ.choose_spec
    obtain ⟨hSS, hzS⟩ := realization_unique hR hh₀ hRW hKF hS' hS hx' hx hpos
    change act hQ.choose.1⁻¹ ((span ℝ hQ.choose.2.1)ᗮ.starProjection H) = _
    rw [hzS _ (starProjection_apply_mem _ H), hSS]
  refine ⟨Y, ?_, ?_, hY⟩
  · intro Q hQ Q' hQ' v hadj
    obtain ⟨h, hh, rfl⟩ := (Finset.mem_filter.mp hQ).2
    obtain ⟨h₂, hh₂, rfl⟩ := (Finset.mem_filter.mp hQ').2
    obtain ⟨w, S, hS, hw, hx⟩ := exists_realization_of_isRegular hR hh₀ hRW hdom hJ hh
    obtain ⟨w₂, S₂, hS₂, hw₂, hx₂⟩ := exists_realization_of_isRegular hR hh₀ hRW hdom hJ hh₂
    have e1 := act_inv_apply_apply (act := act) w h
    have e2 := act_inv_apply_apply (act := act) w₂ h₂
    rw [← e1, ← e2] at hadj ⊢
    obtain ⟨hv1, -, hadj3⟩ := hadj
    obtain ⟨b, hb, hbS, hv⟩ := (mem_simpleRoots_iff hR hh₀ hRW hJ hw hx rfl v).mp hv1
    have hfix := apply_inv_apply_eq_of_isAdjacentAlong hR hh₀ hRW hKF hS hw hx
      (isSimpleFacePoint_mem_chamberClosure hx₂) rfl hadj3 hb hv
    obtain ⟨c, hc, hcY⟩ := exists_sub_eq_smul hR hh₀ hD hS hw hw₂ hb hbS hfix hH
    refine ⟨c, hc, Subtype.ext ?_⟩
    rw [Submodule.coe_sub, hY w S _ hS hw hx, hY w₂ S₂ _ hS₂ hw₂ hx₂, Submodule.coe_smul, hv,
      hcY]
  · intro Q
    simp only [Y]
    split_ifs with hQ
    · rw [Submodule.coe_mk, LinearIsometryEquiv.norm_map]
      exact norm_starProjection_apply_le _ H
    · simp

end Chambers

end Langlands.GMFamily
