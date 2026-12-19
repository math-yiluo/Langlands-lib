import Langlands.Endoscopy.Weighted.WeightProjection
import Langlands.LinearAlgebra.GMFamilyDescentVolume
import Langlands.LinearAlgebra.GMFamilyRootWalls
import Langlands.LinearAlgebra.GMFamilyChamberFaces
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis
import Langlands.LinearAlgebra.GMFamiliesFaces
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Proof of the projected orthogonal-set volume identity -/

noncomputable section

namespace Langlands.Endoscopy.Weighted.WeightProjection

open Langlands.GMFamily
open scoped RealInnerProductSpace
open Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Galleries of chambers -/

/-- A chamber other than the chamber of a regular `w` has a simple wall separating it from `w`. -/
theorem exists_wall {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    {T : Finset E} (hT : T ∈ parabolics R a) {w : E} (hw : IsRegular R a w)
    (hne : T ≠ posSet R w) :
    ∃ α ∈ T, ⟪α, w⟫ < 0 ∧ restrictedRoot a α ∈ simpleRoots a T := by
  by_contra hcon
  push Not at hcon
  have hsimp : ∀ i : simpleRoots a T, 0 ≤ ⟪(i : a), (⟨w, hw.1⟩ : a)⟫ := by
    intro i
    obtain ⟨α, hα, hαi⟩ := exists_root_of_mem_simpleRoots i
    have h1 := hcon α hα
    rw [Submodule.coe_inner, ← hαi, inner_restrictedRoot hw.1]
    by_contra h2
    push Not at h2
    exact absurd (h1 h2) (by simp [hαi])
  have hnn := nonneg_posSet_of_nonneg_simpleRoots hT ⟨w, hw.1⟩ hsimp
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.1 hT
  have hsub : posSet R p ⊆ posSet R w := by
    intro α hα
    have hα' := Finset.mem_filter.1 hα
    have h0 := hnn α hα
    have hne0 : restrictedRoot a α ≠ 0 := by
      intro h
      have := inner_restrictedRoot (a := a) (x := α) hp.1
      rw [h] at this
      simp at this
      linarith [hα'.2]
    exact Finset.mem_filter.2 ⟨hα'.1, lt_of_le_of_ne h0 (hw.2 α hα'.1 hne0).symm⟩
  exact hne (parabolic_eq_of_subset hR hT (mem_faces_iff.2 ⟨w, hw.1, rfl⟩) hsub)

/-- Crossing the simple wall `restrictedRoot a α` of `T`, where `α` is negative at the regular
point `w`, gives a chamber `T'` with fewer roots on the wrong side of `w`. -/
theorem crossing {R : Finset E} {a : Submodule ℝ E}
    {T T' : Finset E} (hT : T ∈ parabolics R a) (hT' : T' ∈ parabolics R a)
    {w : E} (hw : IsRegular R a w) {α : E} (hαw : ⟪α, w⟫ < 0)
    (hadj : IsAdjacentAlong R a T T' (restrictedRoot a α)) :
    α ∉ T' ∧ (∀ β ∈ T', β ∉ posSet R w → β ∈ T) ∧
      (∀ β ∈ posSet R w, β ∉ T' → β ∉ T) := by
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.1 hT
  obtain ⟨p', hp', rfl⟩ := mem_parabolics_iff.1 hT'
  have hvp' : ⟪(restrictedRoot a α : E), p'⟫ < 0 := by
    have h := simpleRoot_pos (R := R) (h := (⟨p', hp'.1⟩ : a)) hadj.2.1
    simp only [Submodule.coe_inner, inner_neg_left] at h
    linarith
  have hvw : ⟪(restrictedRoot a α : E), w⟫ < 0 := by
    rw [inner_restrictedRoot hw.1]; exact hαw
  have key : ∀ β : E, ∀ t : ℝ, restrictedRoot a β = t • restrictedRoot a α →
      ∀ x ∈ a, ⟪β, x⟫ = t * ⟪(restrictedRoot a α : E), x⟫ := by
    intro β t ht x hx
    rw [← inner_restrictedRoot hx, ht, Submodule.coe_smul, real_inner_smul_left]
  refine ⟨fun h => ?_, fun β hβ hβw => ?_, fun β hβw hβ' => ?_⟩
  · have := (mem_posSet.1 h).2
    rw [← inner_restrictedRoot hp'.1] at this
    linarith
  · obtain ⟨hβR, hβp'⟩ := mem_posSet.1 hβ
    by_cases hmult : ∃ t : ℝ, restrictedRoot a β = t • restrictedRoot a α
    · obtain ⟨t, ht⟩ := hmult
      rw [key β t ht p' hp'.1] at hβp'
      have ht0 : t < 0 := by nlinarith
      exact absurd (mem_posSet.2 ⟨hβR, by rw [key β t ht w hw.1]; nlinarith⟩) hβw
    · push Not at hmult
      exact (hadj.2.2 β hβR hmult).2 hβ
  · obtain ⟨hβR, hβw'⟩ := mem_posSet.1 hβw
    by_cases hmult : ∃ t : ℝ, restrictedRoot a β = t • restrictedRoot a α
    · obtain ⟨t, ht⟩ := hmult
      rw [key β t ht w hw.1] at hβw'
      have ht0 : t < 0 := by nlinarith
      exact fun _ => hβ' (mem_posSet.2 ⟨hβR, by rw [key β t ht p' hp'.1]; nlinarith⟩)
    · push Not at hmult
      exact fun h => hβ' ((hadj.2.2 β hβR hmult).1 h)

/-- **Gallery lemma.** If `q ∈ a` is nonnegative on the roots positive at the regular point `w`,
the chamber of `w` maximizes `⟪q, Y ·⟫`; when `q` is positive on the roots positive at `w` but
not in `T`, equality at `T` forces `Y T = Y (posSet R w)`. -/
theorem gallery {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y) {q w : E} (hq : q ∈ a)
    (hw : IsRegular R a w) (hqw : ∀ β ∈ posSet R w, 0 ≤ ⟪β, q⟫) :
    ∀ (n : ℕ) (T : Finset E), T ∈ parabolics R a → (T \ posSet R w).card = n →
      ⟪q, (Y T : E)⟫ ≤ ⟪q, (Y (posSet R w) : E)⟫ ∧
      ((∀ β ∈ posSet R w, β ∉ T → 0 < ⟪β, q⟫) →
        ⟪q, (Y T : E)⟫ = ⟪q, (Y (posSet R w) : E)⟫ → Y T = Y (posSet R w)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hT hn
  by_cases hTw : T = posSet R w
  · subst hTw
    exact ⟨le_rfl, fun _ _ => rfl⟩
  obtain ⟨α, hαT, hαw, hv⟩ := exists_wall hR hT hw hTw
  obtain ⟨T', hT', hadj⟩ := exists_adjacentAlong hR ha hT hv
  obtain ⟨h1, h2, h3⟩ := crossing hT hT' hw hαw hadj
  obtain ⟨r, hr0, hr⟩ := hY T hT T' hT' _ hadj
  have hαR : α ∈ R := Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1 hαT
  have hnegα : -α ∈ posSet R w :=
    mem_posSet.2 ⟨hR.neg_mem hαR, by rw [inner_neg_left]; linarith⟩
  have hαq : ⟪α, q⟫ ≤ 0 := by
    have := hqw _ hnegα
    rw [inner_neg_left] at this
    linarith
  have hqv : ⟪q, (restrictedRoot a α : E)⟫ = ⟪α, q⟫ := by
    rw [real_inner_comm, inner_restrictedRoot hq]
  have hYT' : ⟪q, (Y T' : E)⟫ = ⟪q, (Y T : E)⟫ - r * ⟪α, q⟫ := by
    have hc : (Y T' : E) = (Y T : E) - r • (restrictedRoot a α : E) := by
      have := congrArg (fun x : a => (x : E)) hr
      simp only [Submodule.coe_sub, Submodule.coe_smul] at this
      rw [← this]
      abel
    rw [hc, inner_sub_right, real_inner_smul_right, hqv]
  have hcard : (T' \ posSet R w).card < n := by
    rw [← hn]
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨α, ?_, ?_⟩
    · intro β hβ
      obtain ⟨hβT', hβw⟩ := Finset.mem_sdiff.1 hβ
      exact Finset.mem_sdiff.2 ⟨h2 β hβT' hβw, hβw⟩
    · exact Finset.mem_sdiff.2 ⟨hαT, fun h => by linarith [(mem_posSet.1 h).2]⟩
    · exact fun h => h1 (Finset.mem_sdiff.1 h).1
  obtain ⟨ih1, ih2⟩ := ih _ hcard T' hT' rfl
  refine ⟨?_, fun hstrict heq => ?_⟩
  · have : 0 ≤ r * -⟪α, q⟫ := mul_nonneg hr0 (by linarith)
    linarith
  · have hαq' : ⟪α, q⟫ < 0 := by
      have hnot : -α ∉ T := by
        obtain ⟨p, -, hTp⟩ := mem_parabolics_iff.1 hT
        rw [hTp] at hαT ⊢
        intro h
        have h1' := (mem_posSet.1 hαT).2
        have h2' := (mem_posSet.1 h).2
        rw [inner_neg_left] at h2'
        linarith
      have := hstrict _ hnegα hnot
      rw [inner_neg_left] at this
      linarith
    have hr' : r = 0 := by
      by_contra hne
      have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
      have : 0 < r * -⟪α, q⟫ := mul_pos hrpos (by linarith)
      linarith
    have hYeq : Y T = Y T' := by
      rw [hr', zero_smul, sub_eq_zero] at hr
      exact hr
    rw [hYeq]
    refine ih2 (fun β hβ hβT' => hstrict β hβ (h3 β hβ hβT')) ?_
    rw [← hYeq]
    exact heq

/-- Every chamber containing the roots positive at `q ∈ a` maximizes `⟪q, Y ·⟫`. -/
theorem inner_le_of_posSet_subset {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {q : E} (hq : q ∈ a) {S : Finset E} (hS : S ∈ parabolics R a) (hqS : posSet R q ⊆ S)
    {T : Finset E} (hT : T ∈ parabolics R a) : ⟪q, (Y T : E)⟫ ≤ ⟪q, (Y S : E)⟫ := by
  obtain ⟨p, hp, rfl⟩ := mem_parabolics_iff.1 hS
  refine (gallery hR ha hY hq hp ?_ _ T hT rfl).1
  intro β hβ
  by_contra hneg
  push Not at hneg
  have hβR := (mem_posSet.1 hβ).1
  have := hqS (mem_posSet.2 ⟨hR.neg_mem hβR, by rw [inner_neg_left]; linarith⟩)
  have h1 := (mem_posSet.1 this).2
  have h2 := (mem_posSet.1 hβ).2
  rw [inner_neg_left] at h1
  linarith

/-- A chamber maximizing `⟪q, Y ·⟫` has the same vertex as a chamber containing the roots
positive at `q`. -/
theorem exists_chamber_eq_of_isMax {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {q : E} (hq : q ∈ a) {T : Finset E} (hT : T ∈ parabolics R a)
    (hmax : ∀ T' ∈ parabolics R a, ⟪q, (Y T' : E)⟫ ≤ ⟪q, (Y T : E)⟫) :
    ∃ S ∈ parabolics R a, posSet R q ⊆ S ∧ Y S = Y T := by
  obtain ⟨h, hh, hTh⟩ := mem_parabolics_iff.1 hT
  obtain ⟨t, ht, hsign⟩ := exists_pos_perturbation R q h
  have hwa : q + t • h ∈ a := a.add_mem hq (a.smul_mem t hh.1)
  have hwinner : ∀ x, ⟪x, q + t • h⟫ = ⟪x, q⟫ + t * ⟪x, h⟫ := fun x => by
    rw [inner_add_right, real_inner_smul_right]
  have hwreg : IsRegular R a (q + t • h) := by
    refine ⟨hwa, fun α hα hne => ?_⟩
    rcases lt_trichotomy ⟪α, q⟫ 0 with hlt | heq | hgt
    · exact ((hsign α hα).2 hlt).ne
    · rw [hwinner, heq, zero_add]
      exact mul_ne_zero ht.ne' (hh.2 α hα hne)
    · exact ((hsign α hα).1 hgt).ne'
  have hsub : posSet R q ⊆ posSet R (q + t • h) := fun β hβ =>
    mem_posSet.2 ⟨(mem_posSet.1 hβ).1, (hsign β (mem_posSet.1 hβ).1).1 (mem_posSet.1 hβ).2⟩
  have hqw : ∀ β ∈ posSet R (q + t • h), 0 ≤ ⟪β, q⟫ := by
    intro β hβ
    obtain ⟨hβR, hβw⟩ := mem_posSet.1 hβ
    by_contra hneg
    push Not at hneg
    linarith [(hsign β hβR).2 hneg]
  have hS : posSet R (q + t • h) ∈ parabolics R a := mem_parabolics_iff.2 ⟨_, hwreg, rfl⟩
  obtain ⟨hG1, hG⟩ := gallery hR ha hY hq hwreg hqw _ T hT rfl
  refine ⟨posSet R (q + t • h), hS, hsub, (hG ?_ (le_antisymm hG1 (hmax _ hS))).symm⟩
  intro β hβ hβT
  obtain ⟨hβR, hβw⟩ := mem_posSet.1 hβ
  have hβh : ⟪β, h⟫ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hβT (by rw [hTh]; exact mem_posSet.2 ⟨hβR, hpos⟩)
  rcases lt_trichotomy ⟪β, q⟫ 0 with hlt | heq | hgt
  · linarith [(hsign β hβR).2 hlt]
  · rw [hwinner, heq] at hβw
    nlinarith
  · exact hgt

/-- The vertices of chambers containing the roots positive at `q ∈ a` differ by vectors of
`a ⊓ (faceSpace R a (posSet R q))ᗮ`. -/
theorem sub_mem_faceOrthogonal {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    {q : E} (hq : q ∈ a) {S S' : Finset E} (hS : S ∈ parabolics R a)
    (hS' : S' ∈ parabolics R a) (hqS : posSet R q ⊆ S) (hqS' : posSet R q ⊆ S') :
    (Y S : E) - Y S' ∈ a ⊓ (faceSpace R a (posSet R q))ᗮ := by
  refine Submodule.mem_inf.2 ⟨a.sub_mem (Y S).2 (Y S').2, ?_⟩
  rw [Submodule.mem_orthogonal]
  intro d hd
  have hda : d ∈ a := by
    unfold faceSpace at hd
    exact (Submodule.mem_inf.1 hd).1
  rw [faceSpace_posSet_eq hR ha hq, mem_leviSpaceOf_iff] at hd
  obtain ⟨t, ht, hsign⟩ := exists_pos_perturbation R q d
  have hq' : q + t • d ∈ a := a.add_mem hq (a.smul_mem t hda)
  have hsub : posSet R (q + t • d) ⊆ posSet R q := by
    intro β hβ
    obtain ⟨hβR, hβ'⟩ := mem_posSet.1 hβ
    refine mem_posSet.2 ⟨hβR, ?_⟩
    rcases lt_trichotomy ⟪β, q⟫ 0 with hlt | heq | hgt
    · linarith [(hsign β hβR).2 hlt]
    · rw [inner_add_right, real_inner_smul_right, heq, hd β hβR heq] at hβ'
      simp at hβ'
    · exact hgt
  have e1 := inner_le_of_posSet_subset hR ha hY hq hS hqS hS'
  have e2 := inner_le_of_posSet_subset hR ha hY hq hS' hqS' hS
  have e3 := inner_le_of_posSet_subset hR ha hY hq' hS (hsub.trans hqS) hS'
  have e4 := inner_le_of_posSet_subset hR ha hY hq' hS' (hsub.trans hqS') hS
  simp only [inner_add_left, real_inner_smul_left] at e3 e4
  rw [inner_sub_right]
  have h0 : t * (⟪d, (Y S : E)⟫ - ⟪d, (Y S' : E)⟫) = 0 := by nlinarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact absurd h ht.ne'
  · linarith

/-! ## A minimizer of a maximum of affine functions -/

/-- If `v` is an interior point of the hull of the `u i`, then for some `η` the point `v` lies in
the hull of the `u i` with `c i + ⟪η, u i⟫` maximal: minimize `max_i (c i + ⟪η, u i - v⟫)` and
separate `v` from the hull of the active points at a minimizer. -/
theorem exists_mem_convexHull_argmax {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {ι : Type*} [Fintype ι]
    (u : ι → F) (c : ι → ℝ) {v : F} (hv : v ∈ interior (convexHull ℝ (Set.range u))) :
    ∃ η : F, v ∈ convexHull ℝ (u '' {i | ∀ j, c j + ⟪η, u j⟫ ≤ c i + ⟪η, u i⟫}) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨_, i, rfl⟩ := convexHull_nonempty_iff.1 ⟨v, interior_subset hv⟩
    exact ⟨i, Finset.mem_univ i⟩
  let h : F → ι → ℝ := fun η i => c i + ⟪η, u i⟫ - ⟪η, v⟫
  let g : F → ℝ := fun η => Finset.univ.sup' hne (h η)
  have hg_cont : Continuous g :=
    Continuous.finset_sup'_apply (f := fun i η => h η i) hne fun i _ => by
      simp only [h]
      fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hv)
  set m := Finset.univ.inf' hne c with hm
  have hcoer : ∀ η, m + ε / 2 * ‖η‖ ≤ g η := by
    intro η
    have hx : v + (ε / 2 / ‖η‖) • η ∈ convexHull ℝ (Set.range u) := by
      by_cases hη : η = 0
      · subst hη
        simpa using interior_subset hv
      · apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.2 hη)]
        linarith
    obtain ⟨y, ⟨i, rfl⟩, hy⟩ :=
      ((innerₛₗ ℝ η).convexOn convex_univ).exists_ge_of_mem_convexHull (Set.subset_univ _) hx
    replace hy : ⟪η, v + (ε / 2 / ‖η‖) • η⟫ ≤ ⟪η, u i⟫ := hy
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hy
    have h1 : ε / 2 / ‖η‖ * ‖η‖ ^ 2 = ε / 2 * ‖η‖ := by
      rcases eq_or_ne ‖η‖ 0 with h0 | h0
      · simp [h0]
      · rw [sq, ← mul_assoc, div_mul_cancel₀ _ h0]
    have h2 : h η i ≤ g η := Finset.le_sup' (h η) (Finset.mem_univ i)
    have h3 : m ≤ c i := Finset.inf'_le c (Finset.mem_univ i)
    simp only [h] at h2
    linarith
  have hρ : 0 ≤ (g 0 - m) / (ε / 2) := by
    have := hcoer 0
    rw [norm_zero, mul_zero, add_zero] at this
    exact div_nonneg (by linarith) (by positivity)
  obtain ⟨η₀, -, hmin⟩ := (isCompact_closedBall (0 : F) ((g 0 - m) / (ε / 2))).exists_isMinOn
    (Metric.nonempty_closedBall.2 hρ) hg_cont.continuousOn
  have hglob : ∀ η, g η₀ ≤ g η := by
    intro η
    by_cases hη : η ∈ Metric.closedBall (0 : F) ((g 0 - m) / (ε / 2))
    · exact hmin hη
    · have h0 : g η₀ ≤ g 0 := hmin (Metric.mem_closedBall_self hρ)
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hη
      have h1 := hcoer η
      have h2 : ε / 2 * ((g 0 - m) / (ε / 2)) = g 0 - m := by field_simp
      nlinarith
  refine ⟨η₀, ?_⟩
  by_contra hnot
  have hC : IsClosed (convexHull ℝ
      (u '' {i | ∀ j, c j + ⟪η₀, u j⟫ ≤ c i + ⟪η₀, u i⟫})) :=
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed
  obtain ⟨f, r, hf, hfv⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hC hnot
  set d := (InnerProductSpace.toDual ℝ F).symm f
  have hd : ∀ x, ⟪d, x⟫ = f x := fun x => InnerProductSpace.toDual_symm_apply
  have hev : ∀ i, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), h (η₀ + t • d) i < g η₀ := by
    intro i
    by_cases hi : ∀ j, c j + ⟪η₀, u j⟫ ≤ c i + ⟪η₀, u i⟫
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hfi : f (u i) < r := hf _ (subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      have hgi : g η₀ = h η₀ i := le_antisymm
        (Finset.sup'_le _ _ fun j _ => by simp only [h]; linarith [hi j])
        (Finset.le_sup' _ (Finset.mem_univ i))
      rw [hgi]
      simp only [h, inner_add_left, real_inner_smul_left, hd]
      have : (0 : ℝ) < t := ht
      nlinarith
    · have hlt : h η₀ i < g η₀ := by
        push Not at hi
        obtain ⟨j, hj⟩ := hi
        have := Finset.le_sup' (h η₀) (Finset.mem_univ j)
        simp only [h] at this ⊢
        linarith
      have hcont : Continuous fun t : ℝ => h (η₀ + t • d) i := by
        simp only [h]
        fun_prop
      have := (hcont.tendsto 0).eventually
        (eventually_lt_nhds (by rw [zero_smul, add_zero]; exact hlt))
      exact this.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht⟩ := (Filter.eventually_all.2 hev).exists
  have : g (η₀ + t • d) < g η₀ := (Finset.sup'_lt_iff _).2 fun i _ => ht i
  linarith [hglob (η₀ + t • d)]

/-! ## Faces of hulls -/

/-- Translates of a submodule are convex. -/
theorem convex_sub_mem {M : Type*} [AddCommGroup M] [Module ℝ M] (W : Submodule ℝ M) (y : M) :
    Convex ℝ {z : M | z - y ∈ W} := by
  intro x hx x' hx' s t _ _ hst
  have h : s • x + t • x' - y = s • (x - y) + t • (x' - y) := by
    calc s • x + t • x' - y = s • x + t • x' - (s + t) • y := by rw [hst, one_smul]
      _ = s • (x - y) + t • (x' - y) := by simp only [smul_sub, add_smul]; abel
  show s • x + t • x' - y ∈ W
  rw [h]
  exact W.add_mem (W.smul_mem s hx) (W.smul_mem t hx')

omit [FiniteDimensional ℝ E] in
/-- Bounds for `⟪p, ·⟫` pass to hulls. -/
theorem inner_le_of_mem_convexHull {T : Set E} {p : E} {M : ℝ} (hT : ∀ z ∈ T, ⟪p, z⟫ ≤ M)
    {x : E} (hx : x ∈ convexHull ℝ T) : ⟪p, x⟫ ≤ M :=
  convexHull_min (t := {z | ⟪p, z⟫ ≤ M}) hT (convex_halfSpace_le (innerₛₗ ℝ p).isLinear M) hx

omit [FiniteDimensional ℝ E] in
/-- A point of the hull of a set on which `⟪p, ·⟫ ≤ M`, at which `⟪p, ·⟫ ≥ M`, lies in the hull
of the points of the set where `⟪p, ·⟫ = M`. -/
theorem mem_convexHull_inter_of_le {T : Set E} {p : E} {M : ℝ} (hT : ∀ z ∈ T, ⟪p, z⟫ ≤ M)
    {x : E} (hx : x ∈ convexHull ℝ T) (hM : M ≤ ⟪p, x⟫) :
    x ∈ convexHull ℝ {z ∈ T | ⟪p, z⟫ = M} := by
  obtain ⟨κ, _, w, y, hw0, hw1, hyT, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  have hnn : ∀ i, 0 ≤ w i * (M - ⟪p, y i⟫) := fun i =>
    mul_nonneg (hw0 i) (by linarith [hT _ (hyT i)])
  have hsum : ∑ i, w i * (M - ⟪p, y i⟫) = 0 := by
    have h1 : ⟪p, ∑ i, w i • y i⟫ = ∑ i, w i * ⟪p, y i⟫ := by
      rw [inner_sum]
      simp [real_inner_smul_right]
    have h2 : ∑ i, w i * (M - ⟪p, y i⟫) = M - ∑ i, w i * ⟪p, y i⟫ := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
    have h3 : 0 ≤ ∑ i, w i * (M - ⟪p, y i⟫) := Finset.sum_nonneg fun i _ => hnn i
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hsum
  rw [← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0) (fun i _ h hw => h (by rw [hw, zero_smul]))]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => hw0 i) ?_
    fun i hi => subset_convexHull ℝ _ ⟨hyT i, ?_⟩
  · rw [Finset.sum_filter_ne_zero]
    exact hw1
  · rcases mul_eq_zero.1 (hzero i (Finset.mem_univ i)) with h | h
    · exact absurd h (Finset.mem_filter.1 hi).2
    · linarith

/-! ## Projections and descent maps -/

omit [FiniteDimensional ℝ E] in
theorem inner_orthogonalProjectionOnto_of_mem {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    {e : E} (he : e ∈ V) (x : E) : ⟪e, (V.orthogonalProjectionOnto x : E)⟫ = ⟪e, x⟫ := by
  rw [Submodule.coe_orthogonalProjectionOnto_apply, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 he]

omit [FiniteDimensional ℝ E] in
/-- The Levi flats of `a` contain every subspace of the central space. -/
theorem le_of_mem_leviSpaces {R : Finset E} {a z L : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hL : L ∈ leviSpaces R a) : z ≤ L := by
  obtain ⟨h, -, rfl⟩ := (mem_leviSpaces_iff_exists_point hR ha).1 hL
  exact hzR.trans (centralSpace_le_leviSpaceOf h)

/-- When `b ⊔ L = a`, the projection of `a ⊓ Lᗮ` to `b ⊓ zᗮ` is injective. -/
theorem descentProjection_injective {a b z L : Submodule ℝ E} (hzb : z ≤ b) (hzL : z ≤ L)
    (hbL : b ⊔ L = a) : Function.Injective (descentProjection b z a L) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hxmem⟩ hx
  have hxa := (Submodule.mem_inf.1 hxmem).1
  have hxL := (Submodule.mem_inf.1 hxmem).2
  have hproj : (b ⊓ zᗮ).orthogonalProjectionOnto x = 0 := hx
  have hperp : ∀ y ∈ b ⊓ zᗮ, ⟪y, x⟫ = 0 := fun y hy => by
    rw [← inner_orthogonalProjectionOnto_of_mem hy, hproj]
    simp
  rw [← hbL] at hxa
  obtain ⟨y, hy, l, hl, rfl⟩ := Submodule.mem_sup.1 hxa
  have hl0 : ⟪l, y + l⟫ = 0 := (Submodule.mem_orthogonal _ _).1 hxL l hl
  have hz0 : ⟪z.starProjection y, y + l⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hxL _ (hzL (z.starProjection_apply_mem y))
  have hv0 : ⟪y - z.starProjection y, y + l⟫ = 0 :=
    hperp _ (Submodule.mem_inf.2 ⟨b.sub_mem hy (hzb (z.starProjection_apply_mem y)),
      z.sub_starProjection_mem_orthogonal y⟩)
  have hyy : ⟪y + l, y + l⟫ = 0 := by
    rw [inner_sub_left] at hv0
    rw [inner_add_left]
    linarith
  have h0 : y + l = 0 := inner_self_eq_zero.1 hyy
  simp [h0]

/-- `dDescent` is the norm-determinant of the descent projection when it is nonzero. -/
theorem dDescent_eq_normDet' {a b z L : Submodule ℝ E} (hzb : z ≤ b) (hba : b ≤ a)
    (hzL : z ≤ L) (hd : dDescent b z a L ≠ 0) :
    dDescent b z a L = (descentProjection b z a L).normDet := by
  let B := stdOrthonormalBasis ℝ (a ⊓ Lᗮ : Submodule ℝ E)
  have h1 := dDescent_mul_gramVolume hzb hba hzL hd B.toBasis
  have hg1 : gramVolume (fun i => (B.toBasis i : E)) = 1 := by
    have : Matrix.gram ℝ (fun i => (B i : E)) = 1 :=
      Matrix.gram_eq_one_iff_orthonormal.mpr B.orthonormal
    simp only [OrthonormalBasis.coe_toBasis]
    rw [gramVolume, ← Matrix.gram, this]
    convert Real.sqrt_one
    convert Matrix.det_one
    infer_instance
  have hg2 : gramVolume (fun i => (descentProjection b z a L (B.toBasis i) : E)) =
      (descentProjection b z a L).normDet := by
    have h := LinearMap.normDet_sq_eq_det_gram (descentProjection b z a L) B
    simp only [OrthonormalBasis.coe_toBasis]
    rw [gramVolume]
    have hm : (Matrix.of fun i j => ⟪(descentProjection b z a L (B i) : E),
        (descentProjection b z a L (B j) : E)⟫) =
        Matrix.gram ℝ (fun i => descentProjection b z a L (B i)) := by
      ext i j
      simp [Matrix.gram]
    have h' : (Matrix.gram ℝ fun i => descentProjection b z a L (B i)).det =
        (descentProjection b z a L).normDet ^ 2 := by
      convert h.symm using 1
    have h'' := congrArg Real.sqrt h'
    rw [Real.sqrt_sq (LinearMap.normDet_nonneg _)] at h''
    rw [hm]
    convert h'' using 3
  rw [hg1, mul_one] at h1
  exact h1.trans hg2

/-- Proper subspaces and their translates are null. -/
theorem volume_sub_mem_eq_zero {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (K : Submodule ℝ F) (hK : K ≠ ⊤)
    (t : F) : MeasureTheory.volume {v : F | v - t ∈ K} = 0 := by
  have : {v : F | v - t ∈ K} = (fun v => v + -t) ⁻¹' (K : Set F) := by
    ext v
    simp [sub_eq_add_neg]
  rw [this, MeasureTheory.measure_preimage_add_right,
    MeasureTheory.Measure.addHaar_submodule _ K hK]

/-- Volume of the translated image under a linear map between spaces of equal dimension. -/
theorem volume_image_add_linearMap {W F : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (f : W →ₗ[ℝ] F) (hf : Module.finrank ℝ W = Module.finrank ℝ F) (t : F) (s : Set W) :
    MeasureTheory.volume ((fun w => t + f w) '' s) =
      ENNReal.ofReal f.normDet * MeasureTheory.volume s := by
  have h1 : (fun w => t + f w) '' s = (fun v => t + v) '' (f '' s) := by
    rw [Set.image_image]
  rw [h1, Set.image_add_left, MeasureTheory.measure_preimage_add,
    ← LinearMap.euclideanHausdorffMeasure_image_eq_normDet_mul_volume, hf,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- A transverse offset exists. -/
theorem exists_transverseOffset (R : Finset E) {a b : Submodule ℝ E} (hba : b ≤ a) :
    ∃ ξ, IsTransverseOffset R b a ξ := by
  let U : Submodule ℝ E := a ⊓ bᗮ
  let bad := (leviSpaces R a).filter fun L => b ⊔ L ≠ a
  let p : bad → Submodule ℝ U := fun L => (b ⊔ L.1).comap U.subtype
  have hp : ∀ L, p L ≠ ⊤ := by
    rintro ⟨L, hL⟩ htop
    obtain ⟨hL', hLa⟩ := Finset.mem_filter.1 hL
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hL'
    apply hLa
    refine le_antisymm (sup_le hba (faceSpace_le Q)) ?_
    have hU : U ≤ b ⊔ faceSpace R a Q := fun u hu => by
      have : (⟨u, hu⟩ : U) ∈ p ⟨_, hL⟩ := by
        rw [htop]
        exact Submodule.mem_top
      exact Submodule.mem_comap.1 this
    calc a = b ⊔ bᗮ ⊓ a := (Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hba).symm
      _ ≤ b ⊔ faceSpace R a Q := sup_le le_sup_left (by rw [inf_comm]; exact hU)
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨x, x.2, fun L hL hxL => ?_⟩
  by_contra hne
  exact hx ⟨L, Finset.mem_filter.2 ⟨hL, hne⟩⟩ hxL

/-! ## Levi flats and descent points -/

/-- `projectedWeight` for any Borel measurable structure on `E`. -/
theorem projectedWeight_eq [MeasurableSpace E] [BorelSpace E] (V : Submodule ℝ E)
    {I : Type*} [Finite I] (Y : I → E) :
    projectedWeight V Y = MeasureTheory.volume.real
      (convexHull ℝ (Set.range fun i => V.orthogonalProjectionOnto (Y i))) := by
  obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  rfl

/-- A subspace `L ≤ a` is recovered from `a ⊓ Lᗮ`. -/
theorem eq_of_inf_orthogonal_eq {a L L' : Submodule ℝ E} (hL : L ≤ a) (hL' : L' ≤ a)
    (h : a ⊓ Lᗮ = a ⊓ L'ᗮ) : L = L' := by
  rw [← Submodule.orthogonal_inf_orthogonal_inf_of_le hL,
    ← Submodule.orthogonal_inf_orthogonal_inf_of_le hL', inf_comm Lᗮ a, inf_comm L'ᗮ a, h]

/-- Nonzero `dDescent` makes the descent projection a bijection. -/
theorem finrank_eq_of_dDescent_ne_zero {a b z L : Submodule ℝ E} (hzb : z ≤ b) (hba : b ≤ a)
    (hzL : z ≤ L) (hd : dDescent b z a L ≠ 0) :
    Module.finrank ℝ (a ⊓ Lᗮ : Submodule ℝ E) = Module.finrank ℝ (b ⊓ zᗮ : Submodule ℝ E) :=
  (LinearEquiv.ofBijective _ ((dDescent_ne_zero_iff hzb hba hzL).1 hd)).finrank_eq

/-- The range of the descent projection. -/
theorem range_descentProjection (a b z L : Submodule ℝ E) :
    LinearMap.range (descentProjection b z a L) =
      Submodule.map ((b ⊓ zᗮ : Submodule ℝ E).orthogonalProjectionOnto : E →ₗ[ℝ] (b ⊓ zᗮ :
        Submodule ℝ E)) (a ⊓ Lᗮ) := by
  rw [descentProjection, LinearMap.range_comp, Submodule.range_subtype]

/-- Under transversality, a descent point of a Levi flat with nonzero `dDescent` is generic
in the flat. -/
theorem faceSpace_posSet_eq_of_descent {R : Finset E} {a b z : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b)
    (hba : b ≤ a) {ξ : E} (hξ : IsTransverseOffset R b a ξ) {L : Submodule ℝ E}
    (hL : L ∈ leviSpaces R a) (hd : dDescent b z a L ≠ 0) {p : E} (hpL : p ∈ L)
    (hpξ : p - ξ ∈ b ⊓ zᗮ) : faceSpace R a (posSet R p) = L := by
  have hLa : L ≤ a := ((mem_leviSpaces_iff hR ha L).1 hL).1
  have hpa : p ∈ a := hLa hpL
  have hLp : faceSpace R a (posSet R p) ∈ leviSpaces R a :=
    Finset.mem_image.2 ⟨posSet R p, mem_faces_iff.2 ⟨p, hpa, rfl⟩, rfl⟩
  have hLpL : faceSpace R a (posSet R p) ≤ L := by
    rw [faceSpace_posSet_eq hR ha hpa]
    obtain ⟨h, -, rfl⟩ := (mem_leviSpaces_iff_exists_point hR ha).1 hL
    intro y hy
    rw [mem_leviSpaceOf_iff] at hy hpL ⊢
    exact fun x hx hxh => hy x hx (hpL x hx hxh)
  have hpLp : p ∈ faceSpace R a (posSet R p) := by
    rw [faceSpace_posSet_eq hR ha hpa, mem_leviSpaceOf_iff]
    exact fun x _ h => h
  have hξsup : ξ ∈ b ⊔ faceSpace R a (posSet R p) := by
    have : ξ = -(p - ξ) + p := by abel
    rw [this]
    exact Submodule.add_mem_sup (b.neg_mem (Submodule.mem_inf.1 hpξ).1) hpLp
  have hbLp := hξ.2 _ hLp hξsup
  have hzLp := le_of_mem_leviSpaces hR ha hzR hLp
  have hzL := le_of_mem_leviSpaces hR ha hzR hL
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (descentProjection_injective (a := a) hzb hzLp hbLp)
  have h2 := finrank_eq_of_dDescent_ne_zero hzb hba hzL hd
  refine eq_of_inf_orthogonal_eq (hLpL.trans hLa) hLa ?_
  exact (Submodule.eq_of_le_of_finrank_le (inf_le_inf_left a (Submodule.orthogonal_le hLpL))
    (by omega)).symm

/-- The descent point of a Levi flat with nonzero `dDescent`. -/
theorem exists_descentPoint {R : Finset E} {a b z : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b)
    (hba : b ≤ a) {ξ : E} (hξ : IsTransverseOffset R b a ξ) {L : Submodule ℝ E}
    (hL : L ∈ leviSpaces R a) (hd : dDescent b z a L ≠ 0) :
    ∃ p, p ∈ a ∧ p - ξ ∈ b ⊓ zᗮ ∧ descentSection R b z ξ L = posSet R p ∧
      faceSpace R a (posSet R p) = L := by
  have hLa : L ≤ a := ((mem_leviSpaces_iff hR ha L).1 hL).1
  have hzL := le_of_mem_leviSpaces hR ha hzR hL
  obtain ⟨p, ⟨hpL, hpA⟩, -⟩ := existsUnique_descentPoint hzb hba hzL hLa hd hξ.1
  exact ⟨p, hLa (Submodule.mem_inf.1 hpL).1, hpA,
    descentSection_eq_posSet hzb hba hzL hLa hd hξ.1 hpL hpA,
    faceSpace_posSet_eq_of_descent hR ha hzR hzb hba hξ hL hd (Submodule.mem_inf.1 hpL).1 hpA⟩

/-! ## The pieces of the projected hull -/

/-- For a Levi flat `L` with nonzero `dDescent`, the vertices of the chambers containing the
descent section differ by vectors of `a ⊓ Lᗮ`, and projecting their hull to `b ⊓ zᗮ`
multiplies its volume by `dDescent b z a L`. -/
theorem piece_volume {R : Finset E} {a b z : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b)
    (hba : b ≤ a) {ξ : E} (hξ : IsTransverseOffset R b a ξ) {Y : Finset E → a}
    (hY : IsPositiveOrthogonalSet R a Y) {L : Submodule ℝ E}
    (hL : L ∈ leviSpaces R a) (hd : dDescent b z a L ≠ 0) :
    dDescent b z a L * projectedWeight (a ⊓ Lᗮ)
      (fun S : {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} => (Y S.val.val : E)) =
    projectedWeight (b ⊓ zᗮ)
      (fun S : {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} =>
        (Y S.val.val : E)) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨p, hpa, -, hQ, hface⟩ := exists_descentPoint hR ha hzR hzb hba hξ hL hd
  have hzL := le_of_mem_leviSpaces hR ha hzR hL
  rw [projectedWeight_eq, projectedWeight_eq]
  set I := {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} with hIdef
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [Set.range_eq_empty]
  obtain ⟨S0⟩ := hI
  set W : Submodule ℝ E := a ⊓ Lᗮ with hWdef
  set V : Submodule ℝ E := b ⊓ zᗮ with hVdef
  set f : W →ₗ[ℝ] V := descentProjection b z a L with hfdef
  have hW : ∀ S : I, (Y S.val.val : E) - Y S0.val.val ∈ W := by
    intro S
    have h := sub_mem_faceOrthogonal hR ha hY hpa S.val.2 S0.val.2 (hQ ▸ S.2) (hQ ▸ S0.2)
    rwa [hface] at h
  set t : V := V.orthogonalProjectionOnto (Y S0.val.val : E) -
    f (W.orthogonalProjectionOnto (Y S0.val.val : E)) with htdef
  have hkey : ∀ S : I, V.orthogonalProjectionOnto (Y S.val.val : E) =
      t + f (W.orthogonalProjectionOnto (Y S.val.val : E)) := by
    intro S
    have h2 : W.orthogonalProjectionOnto ((Y S.val.val : E) - Y S0.val.val) = ⟨_, hW S⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hW S⟩
    have h3 : f ⟨_, hW S⟩ = V.orthogonalProjectionOnto ((Y S.val.val : E) - Y S0.val.val) := rfl
    have h4 : f (W.orthogonalProjectionOnto (Y S.val.val : E)) =
        f (W.orthogonalProjectionOnto (Y S0.val.val : E)) +
          V.orthogonalProjectionOnto ((Y S.val.val : E) - Y S0.val.val) := by
      rw [← h3, ← h2, map_sub, map_sub]
      abel
    rw [h4, map_sub, htdef]
    abel
  let φ : W →ᵃ[ℝ] V := ⟨fun w => t + f w, f, fun w v => by
    simp only [vadd_eq_add, map_add]
    abel⟩
  have hrange : Set.range (fun S : I => V.orthogonalProjectionOnto (Y S.val.val : E)) =
      φ '' Set.range (fun S : I => W.orthogonalProjectionOnto (Y S.val.val : E)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hkey)
  rw [hrange, ← AffineMap.image_convexHull]
  have hφ : ⇑φ = fun w => t + f w := rfl
  have hfin := finrank_eq_of_dDescent_ne_zero hzb hba hzL hd
  simp only [MeasureTheory.measureReal_def]
  rw [hφ, volume_image_add_linearMap f hfin t, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (LinearMap.normDet_nonneg _), ← dDescent_eq_normDet' hzb hba hzL hd]

/-- Two points of the face hulls of `p, p' ∈ a` with `p - p' ∈ V` and the same projection to
`V`: the first lies in the translates of both orthogonal face spaces. Both points maximize
`⟪p, ·⟫` and `⟪p', ·⟫` over the hull, and the hull points maximizing `⟪p', ·⟫` are hulls of
vertices of chambers containing `posSet R p'`. -/
theorem overlap_core {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (ha : IsLeviSpace R a) {Y : Finset E → a} (hY : IsPositiveOrthogonalSet R a Y)
    (V : Submodule ℝ E) {p p' : E} (hp : p ∈ a) (hp' : p' ∈ a) (hpp' : p - p' ∈ V)
    {S0 S0' : Finset E} (hS0 : S0 ∈ parabolics R a) (hS0' : S0' ∈ parabolics R a)
    (hpS0 : posSet R p ⊆ S0) (hpS0' : posSet R p' ⊆ S0') {x x' : E}
    (hx : x ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a // posSet R p ⊆ S.val} =>
      (Y S.val.val : E)))
    (hx' : x' ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a // posSet R p' ⊆ S.val} =>
      (Y S.val.val : E)))
    (hxx' : x - x' ∈ Vᗮ) :
    x - Y S0 ∈ a ⊓ (faceSpace R a (posSet R p))ᗮ ∧
      x - Y S0' ∈ a ⊓ (faceSpace R a (posSet R p'))ᗮ := by
  have hall : ∀ q, q ∈ a → ∀ S1 ∈ parabolics R a, posSet R q ⊆ S1 →
      ∀ y ∈ Set.range fun S : parabolics R a => (Y S.val : E), ⟪q, y⟫ ≤ ⟪q, (Y S1 : E)⟫ := by
    rintro q hq S1 hS1 hqS1 _ ⟨S, rfl⟩
    exact inner_le_of_posSet_subset hR ha hY hq hS1 hqS1 S.2
  have hsub : ∀ q, (Set.range fun S : {S : parabolics R a // posSet R q ⊆ S.val} =>
      (Y S.val.val : E)) ⊆ Set.range fun S : parabolics R a => (Y S.val : E) := by
    rintro q _ ⟨S, rfl⟩
    exact ⟨S.val, rfl⟩
  have heq : ∀ q, q ∈ a → ∀ S1 ∈ parabolics R a, posSet R q ⊆ S1 → ∀ y,
      y ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a // posSet R q ⊆ S.val} =>
        (Y S.val.val : E)) → ⟪q, y⟫ = ⟪q, (Y S1 : E)⟫ := by
    intro q hq S1 hS1 hqS1 y hy
    refine convexHull_min ?_ (convex_hyperplane (innerₛₗ ℝ q).isLinear _) hy
    rintro _ ⟨S, rfl⟩
    exact le_antisymm (inner_le_of_posSet_subset hR ha hY hq hS1 hqS1 S.val.2)
      (inner_le_of_posSet_subset hR ha hY hq S.val.2 S.2 hS1)
  have h1 := heq p hp S0 hS0 hpS0 x hx
  have h2 := heq p' hp' S0' hS0' hpS0' x' hx'
  have h3 := inner_le_of_mem_convexHull (hall p hp S0 hS0 hpS0) (convexHull_mono (hsub p') hx')
  have h4 := inner_le_of_mem_convexHull (hall p' hp' S0' hS0' hpS0') (convexHull_mono (hsub p) hx)
  have h0 : ⟪p - p', x - x'⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hpp' hxx'
  simp only [inner_sub_left, inner_sub_right] at h0
  have h5 : ⟪p', (Y S0' : E)⟫ ≤ ⟪p', x⟫ := by linarith
  have hx2 := mem_convexHull_inter_of_le
    (fun y hy => hall p' hp' S0' hS0' hpS0' y (hsub p hy)) hx h5
  refine convexHull_min (t := {z : E | z - (Y S0 : E) ∈ a ⊓ (faceSpace R a (posSet R p))ᗮ} ∩
    {z : E | z - (Y S0' : E) ∈ a ⊓ (faceSpace R a (posSet R p'))ᗮ}) ?_
    ((convex_sub_mem _ _).inter (convex_sub_mem _ _)) hx2
  rintro _ ⟨⟨S, rfl⟩, hSM⟩
  refine ⟨sub_mem_faceOrthogonal hR ha hY hp S.val.2 hS0 S.2 hpS0, ?_⟩
  obtain ⟨S'', hS'', hpS'', hYS⟩ := exists_chamber_eq_of_isMax hR ha hY hp' S.val.2
    (fun T hT => by
      rw [hSM]
      exact inner_le_of_posSet_subset hR ha hY hp' hS0' hpS0' hT)
  show (Y S.val.val : E) - (Y S0' : E) ∈ a ⊓ (faceSpace R a (posSet R p'))ᗮ
  rw [← hYS]
  exact sub_mem_faceOrthogonal hR ha hY hp' hS'' hS0' hpS'' hpS0'

/-- The projected face hulls of two distinct Levi flats with nonzero `dDescent` meet in a null
set: their common points lie in a translate of the projection of `(a ⊓ Lᗮ) ⊓ (a ⊓ L'ᗮ)`, a
proper subspace of `b ⊓ zᗮ`. -/
theorem overlap_null [MeasurableSpace E] [BorelSpace E] {R : Finset E} {a b z : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b)
    (hba : b ≤ a) {ξ : E} (hξ : IsTransverseOffset R b a ξ) {Y : Finset E → a}
    (hY : IsPositiveOrthogonalSet R a Y) {L L' : Submodule ℝ E}
    (hL : L ∈ leviSpaces R a) (hd : dDescent b z a L ≠ 0)
    (hL' : L' ∈ leviSpaces R a) (hd' : dDescent b z a L' ≠ 0) (hne : L ≠ L') :
    MeasureTheory.volume
      (convexHull ℝ (Set.range fun S : {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} =>
          (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val.val : E)) ∩
        convexHull ℝ (Set.range fun S : {S : parabolics R a //
          descentSection R b z ξ L' ⊆ S.val} =>
          (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val.val : E))) = 0 := by
  obtain ⟨p, hpa, hpξ, hQ, hface⟩ := exists_descentPoint hR ha hzR hzb hba hξ hL hd
  obtain ⟨p', hpa', hpξ', hQ', hface'⟩ := exists_descentPoint hR ha hzR hzb hba hξ hL' hd'
  have hLa : L ≤ a := ((mem_leviSpaces_iff hR ha L).1 hL).1
  have hLa' : L' ≤ a := ((mem_leviSpaces_iff hR ha L').1 hL').1
  have hzL := le_of_mem_leviSpaces hR ha hzR hL
  have hzL' := le_of_mem_leviSpaces hR ha hzR hL'
  rw [hQ, hQ']
  set V : Submodule ℝ E := b ⊓ zᗮ with hVdef
  set π : E →ₗ[ℝ] V := (V.orthogonalProjectionOnto : E →ₗ[ℝ] V) with hπ
  have hlift : ∀ q : E, convexHull ℝ (Set.range fun S : {S : parabolics R a //
      posSet R q ⊆ S.val} => V.orthogonalProjectionOnto (Y S.val.val : E)) =
      π '' convexHull ℝ (Set.range fun S : {S : parabolics R a // posSet R q ⊆ S.val} =>
        (Y S.val.val : E)) := by
    intro q
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    rfl
  rw [hlift, hlift]
  have hpp' : p - p' ∈ V := by
    have : p - p' = (p - ξ) - (p' - ξ) := by abel
    rw [this]
    exact V.sub_mem hpξ hpξ'
  set W : Submodule ℝ E := a ⊓ Lᗮ with hWdef
  set W' : Submodule ℝ E := a ⊓ L'ᗮ with hW'def
  set K : Submodule ℝ V := Submodule.map π (W ⊓ W') with hKdef
  have hfin := finrank_eq_of_dDescent_ne_zero hzb hba hzL hd
  have hfin' := finrank_eq_of_dDescent_ne_zero hzb hba hzL' hd'
  have hK : K ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ K ≤ Module.finrank ℝ (W ⊓ W' : Submodule ℝ E) :=
      Submodule.finrank_map_le _ _
    have hlt : W ⊓ W' < W := by
      refine lt_of_le_of_ne inf_le_left fun heq => hne ?_
      have hle : W ≤ W' := heq ▸ inf_le_right
      exact eq_of_inf_orthogonal_eq hLa hLa'
        (Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hfin'.symm))
    have h2 := Submodule.finrank_lt_finrank_of_lt hlt
    have h3 : Module.finrank ℝ W = Module.finrank ℝ V := hfin
    rw [htop, finrank_top] at h1
    omega
  have hcore : ∀ x x', x ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a //
      posSet R p ⊆ S.val} => (Y S.val.val : E)) →
      x' ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a //
        posSet R p' ⊆ S.val} => (Y S.val.val : E)) → π x = π x' →
      ∀ S0 S0' : Finset E, S0 ∈ parabolics R a → S0' ∈ parabolics R a →
        posSet R p ⊆ S0 → posSet R p' ⊆ S0' → x - Y S0 ∈ W ∧ x - Y S0' ∈ W' := by
    intro x x' hx hx' hxx' S0 S0' hS0 hS0' hpS0 hpS0'
    have hperp : x - x' ∈ Vᗮ := by
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub]
      exact sub_eq_zero.2 hxx'
    have h := overlap_core hR ha hY V hpa hpa' hpp' hS0 hS0' hpS0 hpS0' hx hx' hperp
    rw [hface, hface'] at h
    exact h
  rcases (π '' convexHull ℝ (Set.range fun S : {S : parabolics R a // posSet R p ⊆ S.val} =>
        (Y S.val.val : E)) ∩ π '' convexHull ℝ (Set.range fun S : {S : parabolics R a //
          posSet R p' ⊆ S.val} => (Y S.val.val : E))).eq_empty_or_nonempty with h | h
  · rw [h, MeasureTheory.measure_empty]
  obtain ⟨_, ⟨x0, hx0, rfl⟩, ⟨x0', hx0', hx00'⟩⟩ := h
  obtain ⟨_, ⟨S0, rfl⟩⟩ := convexHull_nonempty_iff.1 ⟨x0, hx0⟩
  obtain ⟨_, ⟨S0', rfl⟩⟩ := convexHull_nonempty_iff.1 ⟨x0', hx0'⟩
  have e0 := hcore x0 x0' hx0 hx0' hx00'.symm S0.val.val S0'.val.val S0.val.2 S0'.val.2 S0.2 S0'.2
  refine MeasureTheory.measure_mono_null ?_ (volume_sub_mem_eq_zero K hK (π x0))
  rintro _ ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx'⟩⟩
  have e := hcore x x' hx hx' hxx'.symm S0.val.val S0'.val.val S0.val.2 S0'.val.2 S0.2 S0'.2
  show π x - π x0 ∈ K
  rw [← map_sub]
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨?_, ?_⟩)
  · have : x - x0 = (x - Y S0.val.val) - (x0 - Y S0.val.val) := by abel
    rw [this]
    exact W.sub_mem e.1 e0.1
  · have : x - x0 = (x - Y S0'.val.val) - (x0 - Y S0'.val.val) := by abel
    rw [this]
    exact W'.sub_mem e.2 e0.2

/-- An interior point `v` of the projected hull: minimizing a maximum of affine functions gives
`η ∈ b ⊓ zᗮ` such that `v` is a convex combination of the projected vertices maximizing
`⟪ξ + η, ·⟫`. With `L` the Levi flat of `q = ξ + η`, transversality makes the descent projection
of `L` injective. Either it is onto, and then `dDescent b z a L ≠ 0`, the descent section of `L`
is `posSet R q`, and `v` lies in the projected face hull of `L`; or `v` lies in a translate of
the proper subspace given by the projection of `a ⊓ Lᗮ`. -/
theorem covering {R : Finset E} {a b z : Submodule ℝ E}
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hzR : z ≤ centralSpace R) (hzb : z ≤ b)
    (hba : b ≤ a) {ξ : E} (hξ : IsTransverseOffset R b a ξ) {Y : Finset E → a}
    (hY : IsPositiveOrthogonalSet R a Y) {v : ↥(b ⊓ zᗮ)}
    (hv : v ∈ interior (convexHull ℝ (Set.range fun S : parabolics R a =>
      (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E)))) :
    (∃ L ∈ leviSpaces R a, dDescent b z a L ≠ 0 ∧
      v ∈ convexHull ℝ (Set.range fun S : {S : parabolics R a //
        descentSection R b z ξ L ⊆ S.val} =>
          (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val.val : E))) ∨
    (∃ L ∈ leviSpaces R a, ∃ S : parabolics R a,
      Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ)) (a ⊓ Lᗮ) ≠ ⊤ ∧
      v - (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E) ∈
        Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ)) (a ⊓ Lᗮ)) := by
  obtain ⟨η, hη⟩ := exists_mem_convexHull_argmax
    (fun S : parabolics R a => (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E))
    (fun S => ⟪ξ, (Y S.val : E)⟫) hv
  set q : E := ξ + (η : E) with hqdef
  have hξa : ξ ∈ a := (Submodule.mem_inf.1 hξ.1).1
  have hηb : (η : E) ∈ b := (Submodule.mem_inf.1 η.2).1
  have hqa : q ∈ a := a.add_mem hξa (hba hηb)
  have hqform : ∀ j : parabolics R a, ⟪ξ, (Y j.val : E)⟫ +
      ⟪η, (b ⊓ zᗮ).orthogonalProjectionOnto (Y j.val : E)⟫ = ⟪q, (Y j.val : E)⟫ := by
    intro j
    rw [hqdef, inner_add_left, ← inner_orthogonalProjectionOnto_of_mem η.2]
    rfl
  have hmax : ∀ i ∈ {i | ∀ j, (fun S : parabolics R a => ⟪ξ, (Y S.val : E)⟫) j +
      ⟪η, (fun S : parabolics R a => (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E)) j⟫ ≤
      (fun S : parabolics R a => ⟪ξ, (Y S.val : E)⟫) i +
      ⟪η, (fun S : parabolics R a => (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E)) i⟫},
      ∃ S ∈ parabolics R a, posSet R q ⊆ S ∧ Y S = Y i.val := by
    intro i hi
    refine exists_chamber_eq_of_isMax hR ha hY hqa i.2 fun T hT => ?_
    have h := hi ⟨T, hT⟩
    rw [hqform, hqform] at h
    exact h
  obtain ⟨_, ⟨i0, hi0, rfl⟩⟩ := convexHull_nonempty_iff.1 ⟨_, hη⟩
  obtain ⟨Sq, hSq, hqSq, -⟩ := hmax i0 hi0
  set L := faceSpace R a (posSet R q) with hLdef
  have hLmem : L ∈ leviSpaces R a :=
    Finset.mem_image.2 ⟨posSet R q, mem_faces_iff.2 ⟨q, hqa, rfl⟩, rfl⟩
  have hLa : L ≤ a := ((mem_leviSpaces_iff hR ha L).1 hLmem).1
  have hqL : q ∈ L := by
    rw [hLdef, faceSpace_posSet_eq hR ha hqa, mem_leviSpaceOf_iff]
    exact fun x _ h => h
  have hξL : ξ ∈ b ⊔ L := by
    have : ξ = -(η : E) + q := by rw [hqdef]; abel
    rw [this]
    exact Submodule.add_mem_sup (b.neg_mem hηb) hqL
  have hbL := hξ.2 L hLmem hξL
  have hzL := le_of_mem_leviSpaces hR ha hzR hLmem
  have hinj := descentProjection_injective (a := a) hzb hzL hbL
  by_cases hK : Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ))
      (a ⊓ Lᗮ) = ⊤
  · left
    have hsurj : Function.Surjective (descentProjection b z a L) := by
      rw [← LinearMap.range_eq_top, range_descentProjection]
      exact hK
    have hd : dDescent b z a L ≠ 0 := (dDescent_ne_zero_iff hzb hba hzL).2 ⟨hinj, hsurj⟩
    have hqz : q ∈ zᗮ := zᗮ.add_mem (Submodule.orthogonal_le hzb (Submodule.mem_inf.1 hξ.1).2)
      (Submodule.mem_inf.1 η.2).2
    have hqξ : q - ξ ∈ b ⊓ zᗮ := by
      rw [hqdef, add_sub_cancel_left]
      exact η.2
    have hQ := descentSection_eq_posSet (R := R) hzb hba hzL hLa hd hξ.1
      (Submodule.mem_inf.2 ⟨hqL, hqz⟩) hqξ
    refine ⟨L, hLmem, hd, ?_⟩
    rw [hQ]
    refine convexHull_mono ?_ hη
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨S, hS, hqS, hYS⟩ := hmax i hi
    exact ⟨⟨⟨S, hS⟩, hqS⟩, by simp only [hYS]⟩
  · right
    refine ⟨L, hLmem, ⟨Sq, hSq⟩, hK, ?_⟩
    refine convexHull_min (t := {w : ↥(b ⊓ zᗮ) | w - (b ⊓ zᗮ).orthogonalProjectionOnto (Y Sq : E) ∈
      Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ)) (a ⊓ Lᗮ)})
      ?_ (convex_sub_mem _ _) hη
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨S, hS, hqS, hYS⟩ := hmax i hi
    have hC := sub_mem_faceOrthogonal hR ha hY hqa hS hSq hqS hqSq
    show (b ⊓ zᗮ).orthogonalProjectionOnto (Y i.val : E) -
      (b ⊓ zᗮ).orthogonalProjectionOnto (Y Sq : E) ∈
        Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ)) (a ⊓ Lᗮ)
    rw [← hYS, ← map_sub]
    exact Submodule.mem_map_of_mem hC

/-! ## The volume identity -/

/-- The projected orthogonal-set volume identity in twisted weight descent: a transverse offset
exists, and for every transverse offset `ξ` the projected hull of a positive orthogonal set is,
up to null sets, the union of the projected face hulls of the Levi flats with nonzero
`dDescent`, selected by the descent section of `ξ`, which meet in null sets. -/
theorem weightProjection.{u} : WeightProjectionStatement.{u} := by
  intro E _ _ _ R a b z hR ha hzR hzb hba
  refine ⟨exists_transverseOffset R hba, fun ξ hξ Y hY => ?_⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Finset (Submodule ℝ E),
      G = (leviSpaces R a).filter (fun L => dDescent b z a L ≠ 0) := ⟨_, rfl⟩
  have hsum : ∑ L ∈ leviSpaces R a, dDescent b z a L *
      leviFaceWeight R a L Y (descentSection R b z ξ L) =
      ∑ L ∈ G, projectedWeight (b ⊓ zᗮ)
        (fun S : {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} =>
          (Y S.val.val : E)) := by
    rw [hG]
    calc ∑ L ∈ leviSpaces R a, dDescent b z a L *
          leviFaceWeight R a L Y (descentSection R b z ξ L)
        = ∑ L ∈ (leviSpaces R a).filter (fun L => dDescent b z a L ≠ 0), dDescent b z a L *
          leviFaceWeight R a L Y (descentSection R b z ξ L) :=
          (Finset.sum_filter_of_ne (p := fun L => dDescent b z a L ≠ 0)
            fun L _ h hd => h (by simp [hd])).symm
      _ = _ := Finset.sum_congr rfl fun L hL =>
          piece_volume hR ha hzR hzb hba hξ hY (Finset.mem_filter.1 hL).1
            (Finset.mem_filter.1 hL).2
  rw [hsum]
  simp only [projectedWeight_eq]
  obtain ⟨C, hC⟩ : ∃ C : Submodule ℝ E → Set ↥(b ⊓ zᗮ), ∀ L, C L = convexHull ℝ
      (Set.range fun S : {S : parabolics R a // descentSection R b z ξ L ⊆ S.val} =>
        (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val.val : E)) := ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Set ↥(b ⊓ zᗮ), D = convexHull ℝ (Set.range fun S : parabolics R a =>
      (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E)) := ⟨_, rfl⟩
  rw [← hD]
  simp only [← hC]
  have hCfin : ∀ L, MeasureTheory.volume (C L) ≠ ⊤ := fun L => by
    rw [hC]
    exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range _)).measure_lt_top.ne
  simp only [MeasureTheory.measureReal_def]
  rw [← ENNReal.toReal_sum fun L _ => hCfin L]
  congr 1
  have hdisj : Set.Pairwise (G : Set (Submodule ℝ E))
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) C) := by
    intro L hL L' hL' hne
    rw [Finset.mem_coe, hG] at hL hL'
    have hL1 := Finset.mem_filter.1 hL
    have hL2 := Finset.mem_filter.1 hL'
    show MeasureTheory.volume (C L ∩ C L') = 0
    rw [hC, hC]
    exact overlap_null hR ha hzR hzb hba hξ hY hL1.1 hL1.2 hL2.1 hL2.2 hne
  have hmeas : ∀ L ∈ G, MeasureTheory.NullMeasurableSet (C L) MeasureTheory.volume :=
    fun L _ => by
      rw [hC]
      exact (Set.Finite.isCompact_convexHull (𝕜 := ℝ)
        (Set.finite_range _)).isClosed.measurableSet.nullMeasurableSet
  rw [← MeasureTheory.measure_biUnion_finset₀ hdisj hmeas]
  have hsub : (⋃ L ∈ G, C L) ⊆ D := by
    refine Set.iUnion₂_subset fun L _ => ?_
    rw [hC, hD]
    refine convexHull_mono ?_
    rintro _ ⟨S, rfl⟩
    exact ⟨S.val, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Set ↥(b ⊓ zᗮ), N = ⋃ (L : leviSpaces R a) (S : parabolics R a),
      {v | Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ))
          (a ⊓ L.valᗮ) ≠ ⊤ ∧
        v - (b ⊓ zᗮ).orthogonalProjectionOnto (Y S.val : E) ∈
          Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ))
            (a ⊓ L.valᗮ)} := ⟨_, rfl⟩
  have hNnull : MeasureTheory.volume N = 0 := by
    rw [hN]
    refine MeasureTheory.measure_iUnion_null_iff.2 fun L =>
      MeasureTheory.measure_iUnion_null_iff.2 fun S => ?_
    by_cases hKL : Submodule.map ((b ⊓ zᗮ).orthogonalProjectionOnto : E →ₗ[ℝ] ↥(b ⊓ zᗮ))
        (a ⊓ L.valᗮ) = ⊤
    · exact MeasureTheory.measure_mono_null (fun v hv => (hv.1 hKL).elim)
        MeasureTheory.measure_empty
    · exact MeasureTheory.measure_mono_null (fun v hv => hv.2) (volume_sub_mem_eq_zero _ hKL _)
  have hfr : MeasureTheory.volume (frontier D) = 0 := by
    rw [hD]
    exact (convex_convexHull ℝ _).addHaar_frontier MeasureTheory.volume
  have hcover : D ⊆ (⋃ L ∈ G, C L) ∪ (frontier D ∪ N) := by
    intro v hv
    by_cases hint : v ∈ interior D
    · rw [hD] at hint
      rcases covering hR ha hzR hzb hba hξ hY hint with ⟨L, hL, hd, hvL⟩ |
        ⟨L, hL, S, hKL, hvK⟩
      · left
        refine Set.mem_iUnion₂.2 ⟨L, by rw [hG]; exact Finset.mem_filter.2 ⟨hL, hd⟩, ?_⟩
        rw [hC]
        exact hvL
      · right
        right
        rw [hN]
        exact Set.mem_iUnion.2 ⟨⟨L, hL⟩, Set.mem_iUnion.2 ⟨S, hKL, hvK⟩⟩
    · right
      left
      exact ⟨subset_closure hv, hint⟩
  refine le_antisymm ?_ (MeasureTheory.measure_mono hsub)
  calc MeasureTheory.volume D ≤ MeasureTheory.volume ((⋃ L ∈ G, C L) ∪ (frontier D ∪ N)) :=
        MeasureTheory.measure_mono hcover
    _ ≤ MeasureTheory.volume (⋃ L ∈ G, C L) + MeasureTheory.volume (frontier D ∪ N) :=
        MeasureTheory.measure_union_le _ _
    _ = MeasureTheory.volume (⋃ L ∈ G, C L) := by
        rw [MeasureTheory.measure_union_null hfr hNnull, add_zero]

end Langlands.Endoscopy.Weighted.WeightProjection
