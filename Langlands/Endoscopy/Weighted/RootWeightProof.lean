import Langlands.Endoscopy.Weighted.RootWeight
import Langlands.Endoscopy.Weighted.CentralizerWeight
import Langlands.Endoscopy.Weighted.ChamberWeightProof
import Langlands.Endoscopy.Weighted.SegmentVolumeProof
import Langlands.Endoscopy.Weighted.WeightHullProof
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Module

/-! # Chamber weights after signed shifts by restricted roots -/

noncomputable section
open Classical Module
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} {H : Finset E → a}
  {Ω : Type} [Fintype Ω] {α : Ω → E} {t : Ω → ℝ}

private lemma parallel_pos {P : Finset E} (hP : P ∈ parabolics R a)
    {v : a} (hv : v ∈ simpleRoots a P) {β : E} (hβ : β ∈ P)
    {c : ℝ} (hc : restrictedRoot a β = c • v) : 0 < c := by
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hP).2
  let y : a := ⟨x, hx.1⟩
  have hvy := simpleRoot_pos (R := R) (h := y) hv
  have hby : 0 < ⟪restrictedRoot a β, y⟫ := by
    rw [inner_restrictedRoot_subtype]
    exact (Finset.mem_filter.mp hβ).2
  rw [hc, real_inner_smul_left] at hby
  exact pos_of_mul_pos_left hby hvy.le

/-- The upper endpoint choice for one root has a nonnegative wall jump. -/
private lemma endpoint_jump {P Q : Finset E} (hP : P ∈ parabolics R a)
    (hQ : Q ∈ parabolics R a) {v : a} (hv : IsAdjacentAlong R a P Q v)
    {β : E} (hβ : β ∈ R) :
    ∃ d : ℝ, 0 ≤ d ∧ (if β ∈ P then restrictedRoot a β else 0) -
      (if β ∈ Q then restrictedRoot a β else 0) = d • v := by
  by_cases e : β ∈ P ↔ β ∈ Q
  · exact ⟨0, le_rfl, by simp [e]⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, restrictedRoot a β = c • v := by
    by_contra! hn
    exact e (hv.2.2 β hβ hn)
  by_cases hp : β ∈ P
  · have hq : β ∉ Q := fun h => e (iff_of_true hp h)
    exact ⟨c, (parallel_pos hP hv.1 hp hc).le, by simp [hp, hq, hc]⟩
  · have hq : β ∈ Q := by_contra fun h => e (iff_of_false hp h)
    have hc' : restrictedRoot a β = (-c) • (-v) := by simp [hc]
    exact ⟨-c, (parallel_pos hQ hv.2.1 hq hc').le, by simp [hp, hq, hc]⟩

private lemma moved_jump (hH : IsPositiveOrthogonalSet R a (-H)) (hα : ∀ i, α i ∈ R)
    (t : Ω → ℝ) {P Q : Finset E} (hP : P ∈ parabolics R a) (hQ : Q ∈ parabolics R a)
    {v : a} (hv : IsAdjacentAlong R a P Q v) :
    ∃ c : ℝ, ((∀ i, 0 ≤ t i) → 0 ≤ c) ∧
      -moved a H α t P - -moved a H α t Q = c • v := by
  obtain ⟨r, hr, he⟩ := hH P hP Q hQ v hv
  choose d hd he' using fun i => endpoint_jump hP hQ hv (hα i)
  refine ⟨r + ∑ i, t i * d i, fun ht => add_nonneg hr
    (Finset.sum_nonneg fun i _ => mul_nonneg (ht i) (hd i)), ?_⟩
  rw [add_smul, ← he, Finset.sum_smul]
  simp only [Pi.neg_apply, mul_smul, ← he', smul_sub, smul_ite_zero,
    Finset.sum_sub_distrib, moved]
  abel

/-- The symmetric convention translates every one-sided height by the same vector. -/
lemma modified_eq_add_moved (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ) (P : Finset E) :
    modified a H α t P = (∑ i, (t i / 2) • restrictedRoot a (α i)) + moved a H α t P := by
  have h (i : Ω) : (t i / 2) • restrictedRoot a (if α i ∈ P then α i else -α i) =
      (if α i ∈ P then t i • restrictedRoot a (α i) else 0) -
        (t i / 2) • restrictedRoot a (α i) := by
    by_cases hi : α i ∈ P
    · simp only [ite_eq_left hi]
      module
    · simp [hi, restrictedRoot]
  simp only [modified, h, Finset.sum_sub_distrib, moved]
  abel

private lemma family_modified (hH : IsPositiveOrthogonalSet R a (-H))
    (hα : ∀ i, α i ∈ R) (t : Ω → ℝ) :
    IsFamily R a (heightFamily a (modified a H α t)) := by
  rw [heightFamily_eq_exp_neg]
  refine ⟨fun P _ => Complex.contDiff_exp.comp
    (hasTemperateGrowth_imaginaryEval ((-modified a H α t) P)).1, ?_⟩
  intro P hP Q hQ v hv Λ hΛ
  obtain ⟨c, -, hc⟩ := moved_jump hH hα t hP hQ hv
  have he := congrArg Λ hc
  simp only [map_sub, map_neg, map_smul, hΛ, smul_zero, sub_eq_zero, neg_inj] at he
  simp only [Pi.neg_apply, modified_eq_add_moved, map_neg, map_add, he]

private lemma points_moved (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ)
    (P : parabolics R a) :
    points R a (moved a H α t) P = points R a H P +
      ∑ i, if α i ∈ P.val then t i • directions a α i else 0 := by
  rw [points, moved, neg_sub, sub_eq_neg_add, Submodule.coe_add, Submodule.coe_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : α i ∈ P.val <;> simp [hi, directions]

/-- A weakly compatible chamber chooses maximizing endpoints simultaneously. -/
private lemma corner_le (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hH : IsPositiveOrthogonalSet R a (-H)) (hα : ∀ i, α i ∈ R) (ht : ∀ i, 0 ≤ t i)
    {w : E} (hw : w ∈ a) (Q : parabolics R a) (hq : posSet R w ⊆ Q.val)
    (P : parabolics R a) (s : Finset Ω) :
    ⟪w, corners (points R a H) (directions a α) t Finset.univ (P, s)⟫ ≤
      ⟪w, points R a (moved a H α t) Q⟫ := by
  rw [points_moved, corners, ← Finset.sum_ite_mem, inner_add_right, inner_add_right,
    inner_sum, inner_sum]
  refine add_le_add (inner_le_of_posSet_subset hR ha hH Q.property hw hq P.val P.property)
    (Finset.sum_le_sum fun i _ => ?_)
  have hdir : ⟪w, t i • directions a α i⟫ = t i * ⟪α i, w⟫ := by
    rw [real_inner_smul_right, real_inner_comm, directions, inner_restrictedRoot hw]
  by_cases hi : α i ∈ Q.val
  · have hp := (posSet_subset_iff_nonneg hR Q.property ⟨w, hw⟩).mp hq _ hi
    have hnn : 0 ≤ t i * ⟪α i, w⟫ := mul_nonneg (ht i) hp
    by_cases hs : i ∈ s <;> simp [hs, hi, hdir, hnn]
  · have hn : ⟪α i, w⟫ ≤ 0 := le_of_not_gt fun h =>
      hi (hq (Finset.mem_filter.mpr ⟨hα i, h⟩))
    have hnp := mul_nonpos_of_nonneg_of_nonpos (ht i) hn
    by_cases hs : i ∈ s <;> simp [hs, hi, hdir, hnp]

private lemma weight_moved (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hH : IsPositiveOrthogonalSet R a (-H)) (hα : ∀ i, α i ∈ R) (ht : ∀ i, 0 ≤ t i) :
    projectedWeight (relativeSpace R a) (points R a (moved a H α t)) =
      projectedWeight (relativeSpace R a) (corners (points R a H) (directions a α) t Finset.univ) := by
  let V := relativeSpace R a
  let Y (P : parabolics R a) := V.orthogonalProjectionOnto (points R a (moved a H α t) P)
  apply projectedWeight_congr
  apply le_antisymm
  · apply convexHull_mono
    rintro _ ⟨P, rfl⟩
    refine ⟨(P, Finset.univ.filter fun i => α i ∈ P.val), ?_⟩
    simp only [points_moved, corners, Finset.univ_inter, Finset.sum_filter]
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨⟨P, s⟩, rfl⟩
    by_contra hn
    have hc : IsClosed (convexHull ℝ (Set.range Y)) := (Set.finite_range Y).isClosed_convexHull ℝ
    obtain ⟨f, c, hf, hx⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hc hn
    let w := (InnerProductSpace.toDual ℝ V).symm f
    have hw : (w : E) ∈ a := w.property.1
    obtain ⟨Q, hQ, hq⟩ := exists_parabolic_posSet_subset hR hw
    have hle := corner_le hR ha hH hα ht hw ⟨Q, hQ⟩ hq P s
    have hlt : ⟪w, V.orthogonalProjectionOnto (points R a (moved a H α t) ⟨Q, hQ⟩)⟫ <
        ⟪w, V.orthogonalProjectionOnto
          (corners (points R a H) (directions a α) t Finset.univ (P, s))⟫ := by
      rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      exact (hf _ (subset_convexHull ℝ _ ⟨⟨Q, hQ⟩, rfl⟩)).trans hx
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left w] at hlt
    exact hle.not_gt hlt

/-- The symmetric shifts define a family, and nonnegative one-sided shifts
preserve positivity and realize the projected volume of all corners. -/
theorem rootHull : RootHullStatement.{u} := by
  intro E _ _ _ R a hR ha H hH Ω _ α hα t
  refine ⟨family_modified hH hα t, fun ht => ⟨?_, weight_moved hR ha hH hα ht⟩⟩
  intro P hP Q hQ v hv
  obtain ⟨c, hc, he⟩ := moved_jump hH hα t hP hQ hv
  exact ⟨c, hc ht, he⟩

private lemma ray_moved_nonneg (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hH : IsPositiveOrthogonalSet R a (-H)) (hα : ∀ i, α i ∈ R) (ht : ∀ i, 0 ≤ t i)
    {Λ : StrongDual ℝ a} (hΛ : Λ ∈ weightRegular R a) :
    ray R a Λ (moved a H α t) =
      ∑ s : Finset Ω, (piece (relativeSpace R a) (points R a H) (directions a α) t s : ℂ) := by
  obtain ⟨hpos, hvol⟩ := (rootHull E R a hR ha H hH Ω α hα t).2 ht
  have hray := (rayFormula E R a hR ha).2 _ (isFamily_heightFamily hpos) |>.2 Λ hΛ 0
    (moved a H α t) (fun _ _ => (zero_add _).symm)
  rw [← hray, weightHull R a hR ha _ hpos]
  change (projectedWeight (relativeSpace R a) (points R a (moved a H α t)) : ℂ) = _
  rw [hvol, segments E _ _ _ Ω _ _ _ (fun i _ => ht i), Finset.powerset_univ,
    Complex.ofReal_sum]

open Polynomial

/-- The regular-line expression is polynomial in a common increment of all parameters. -/
private lemma ray_polynomial (R : Finset E) (a : Submodule ℝ E) (Λ : StrongDual ℝ a)
    (H : Finset E → a) (α : Ω → E) (t : Ω → ℝ) :
    ∃ p : ℂ[X], ∀ r : ℝ, eval (r : ℂ) p = ray R a Λ (moved a H α (fun i => t i + r)) := by
  let n := finrank ℝ (relativeSpace R a)
  let L (P : Finset E) : ℂ[X] := C (Λ (H P) : ℂ) -
    ∑ i, (C (t i : ℂ) + X) * C (Λ (if α i ∈ P then restrictedRoot a (α i) else 0) : ℂ)
  refine ⟨C (n.factorial : ℂ)⁻¹ * ∑ P ∈ parabolics R a,
    (-(C Complex.I * L P)) ^ n * C (theta a P Λ)⁻¹, fun r => ?_⟩
  simp only [eval_mul, eval_C, eval_finsetSum, eval_pow, eval_neg, L, eval_sub, eval_add,
    eval_X, ray, n, moved, ← smul_ite_zero, map_sub, map_sum, map_smul, smul_eq_mul,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add]

private lemma pieces_polynomial {I : Type*} [Finite I] (V : Submodule ℝ E) (Y : I → E)
    (x : Ω → E) (t : Ω → ℝ) :
    ∃ q : ℂ[X], ∀ r : ℝ, eval (r : ℂ) q =
      ∑ s : Finset Ω, (piece V Y x (fun i => t i + r) s : ℂ) := by
  refine ⟨∑ s : Finset Ω, C (gramVolume (fun j : s => V.starProjection (x j)) : ℂ) *
    (∏ i ∈ s, (C (t i : ℂ) + X)) *
    C (projectedWeight (V ⊓ (Submodule.span ℝ (x '' (s : Set Ω)))ᗮ) Y : ℂ), fun r => ?_⟩
  simp only [piece, eval_finsetSum, eval_prod, eval_mul, eval_C, eval_add, eval_X,
    Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_add]

/-- Extend the segment expansion from nonnegative parameters along a single line. -/
theorem signedSegments : SignedSegmentsStatement.{u} := by
  intro E _ _ _ R a hR ha H hH Ω _ α hα t
  obtain ⟨Λ, hΛ⟩ := (rayFormula E R a hR ha).1
  have hmod := (rayFormula E R a hR ha).2 _ (family_modified hH hα t) |>.2 Λ hΛ _
    (moved a H α t) (fun P _ => modified_eq_add_moved H α t P)
  obtain ⟨p, hp⟩ := ray_polynomial R a Λ H α t
  obtain ⟨q, hq⟩ := pieces_polynomial (relativeSpace R a) (points R a H) (directions a α) t
  obtain ⟨b, hb⟩ := (Set.finite_range t).bddBelow
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.Ici_infinite (-b)).image Complex.ofReal_injective.injOn).mono
    rintro _ ⟨r, hr, rfl⟩
    change eval (r : ℂ) p = eval (r : ℂ) q
    rw [hp, hq]
    apply ray_moved_nonneg hR ha hH hα _ hΛ
    intro i
    exact neg_le_iff_add_nonneg'.mp ((neg_le_neg (hb (Set.mem_range_self i))).trans hr)
  rw [hmod]
  rw [← he] at hq
  simpa only [add_zero] using (hp 0).symm.trans (hq 0)

/-- Signed restricted-root shifts of the twisted weight. -/
theorem rootWeight : RootWeightStatement.{u} := ⟨rootHull, signedSegments⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
