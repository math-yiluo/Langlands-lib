import Langlands.LinearAlgebra.GMFamilyChamberCoordinates
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Faces of the closed chamber cut out by simple roots

Let `R` be a root set in a Euclidean space `E`, `h₀` a point at which no root vanishes, and
`B = positiveSimpleRoots R h₀` the indecomposable roots positive at `h₀`. For a set `S` of
simple roots, the points `x` with `⟪b, x⟫ = 0` for `b ∈ S` and `⟪b, x⟫ > 0` for the other simple
roots form the open face of type `S` of the closed chamber of `h₀` (Bourbaki, *Lie groups and Lie
algebras*, Ch. V, §1 and Ch. VI, §1.5). This file proves the facts about these faces that the
parametrization of the chambers of a Levi space by Weyl sets uses:

* `inner_nonneg_of_isSimpleFacePoint`, `inner_eq_zero_iff_of_isSimpleFacePoint`,
  `inner_pos_iff_of_isSimpleFacePoint`: a root vanishes on the face exactly when it lies in the span
  of `S`, and is positive there exactly when it is positive at `h₀` and not in that span;
* `exists_isSimpleFacePoint`: every face is nonempty;
* `isSimpleFacePoint_add_smul`: the face is open in the subspace `(span S)ᗮ`;
* `apply_mem_of_mem_span_iff`: an isometry preserving `R` which carries the roots in the span of
  `S₁` to those in the span of `S₂` and the positive ones among them to positive roots carries the
  simple roots in the span of `S₁` into `S₂`;
* `inner_nonpos_of_mem_span`: a combination of the simple roots of `S` which is nonnegative on them
  is nonpositive on every other simple root (nonnegativity of the inverse Cartan matrix). -/

noncomputable section

open scoped RealInnerProductSpace
open Submodule Classical

namespace Langlands.GMFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {R : Finset E} {h₀ : E}

/-- `x` lies on the open face of type `S` of the closed chamber of `h₀`: the simple roots of `S`
vanish at `x` and the other simple roots are positive at `x`. -/
def IsSimpleFacePoint (R : Finset E) (h₀ : E) (S : Set E) (x : E) : Prop :=
  (∀ b ∈ S, ⟪b, x⟫ = 0) ∧ ∀ b ∈ positiveSimpleRoots R h₀, b ∉ S → 0 < ⟪b, x⟫

theorem inner_eq_zero_of_mem_span {S : Set E} {x : E} (hzero : ∀ b ∈ S, ⟪b, x⟫ = 0) {y : E}
    (hy : y ∈ span ℝ S) : ⟪y, x⟫ = 0 := by
  induction hy using Submodule.span_induction with
  | mem b hb => exact hzero b hb
  | zero => simp
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]

theorem mem_orthogonal_span_iff {S : Set E} {x : E} :
    x ∈ (span ℝ S)ᗮ ↔ ∀ b ∈ S, ⟪b, x⟫ = 0 := by
  refine ⟨fun hx b hb => (Submodule.mem_orthogonal _ x).mp hx b (subset_span hb), fun h => ?_⟩
  exact (Submodule.mem_orthogonal _ x).mpr fun y hy => inner_eq_zero_of_mem_span h hy

/-- A positive root is nonnegative on a face and vanishes there only if it lies in the span of the
type of the face. -/
theorem inner_nonneg_of_isSimpleFacePoint {S : Set E} {x : E}
    (hx : IsSimpleFacePoint R h₀ S x) {β : E} (hβ : β ∈ posSet R h₀) :
    0 ≤ ⟪β, x⟫ ∧ (⟪β, x⟫ = 0 → β ∈ span ℝ S) := by
  refine AddSubmonoid.closure_induction
    (motive := fun y _ => 0 ≤ ⟪y, x⟫ ∧ (⟪y, x⟫ = 0 → y ∈ span ℝ S)) ?_ ?_ ?_
    (root_mem_closure_positiveSimpleRoots hβ)
  · intro b hb
    by_cases hbS : b ∈ S
    · exact ⟨(hx.1 b hbS).ge, fun _ => subset_span hbS⟩
    · have hp := hx.2 b (Finset.mem_coe.mp hb) hbS
      exact ⟨hp.le, fun h => absurd h hp.ne'⟩
  · simp
  · intro u v _ _ hu hv
    rw [inner_add_left]
    refine ⟨add_nonneg hu.1 hv.1, fun h => add_mem (hu.2 ?_) (hv.2 ?_)⟩
    · linarith [hu.1, hv.1]
    · linarith [hu.1, hv.1]

theorem isSimpleFacePoint_mem_chamberClosure {S : Set E} {x : E}
    (hx : IsSimpleFacePoint R h₀ S x) : x ∈ chamberClosure R h₀ :=
  fun _ hβ => (inner_nonneg_of_isSimpleFacePoint hx hβ).1

theorem mem_posSet_or_neg_mem_posSet (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0) {β : E}
    (hβ : β ∈ R) : β ∈ posSet R h₀ ∨ -β ∈ posSet R h₀ := by
  rcases lt_or_gt_of_ne (hh₀ β hβ) with hn | hp
  · exact Or.inr (mem_posSet_iff.mpr ⟨neg_mem_rootSet hR hβ, by simpa using hn⟩)
  · exact Or.inl (mem_posSet_iff.mpr ⟨hβ, hp⟩)

/-- A root vanishes on a face exactly when it lies in the span of the type of the face. -/
theorem inner_eq_zero_iff_of_isSimpleFacePoint (hR : IsRootSet R)
    (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0) {S : Set E} {x : E} (hx : IsSimpleFacePoint R h₀ S x)
    {β : E} (hβ : β ∈ R) : ⟪β, x⟫ = 0 ↔ β ∈ span ℝ S := by
  refine ⟨fun h => ?_, inner_eq_zero_of_mem_span hx.1⟩
  rcases mem_posSet_or_neg_mem_posSet hR hh₀ hβ with hp | hn
  · exact (inner_nonneg_of_isSimpleFacePoint hx hp).2 h
  · refine (Submodule.neg_mem_iff _).mp ((inner_nonneg_of_isSimpleFacePoint hx hn).2 ?_)
    rw [inner_neg_left, h, neg_zero]

/-- A root is positive on a face exactly when it is positive at `h₀` and does not lie in the span
of the type of the face. -/
theorem inner_pos_iff_of_isSimpleFacePoint (hR : IsRootSet R)
    (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0) {S : Set E} {x : E} (hx : IsSimpleFacePoint R h₀ S x)
    {β : E} (hβ : β ∈ R) : 0 < ⟪β, x⟫ ↔ β ∈ posSet R h₀ ∧ β ∉ span ℝ S := by
  constructor
  · intro h
    refine ⟨?_, fun hs => h.ne' ((inner_eq_zero_iff_of_isSimpleFacePoint hR hh₀ hx hβ).mpr hs)⟩
    rcases mem_posSet_or_neg_mem_posSet hR hh₀ hβ with hp | hn
    · exact hp
    · have := (inner_nonneg_of_isSimpleFacePoint hx hn).1
      rw [inner_neg_left] at this
      linarith
  · rintro ⟨hp, hs⟩
    refine lt_of_le_of_ne (inner_nonneg_of_isSimpleFacePoint hx hp).1 fun h => hs ?_
    exact (inner_nonneg_of_isSimpleFacePoint hx hp).2 h.symm

/-- A simple root in the span of a set of simple roots belongs to that set. -/
theorem mem_of_mem_span_positiveSimpleRoots (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0)
    {S : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) {b : E} (hb : b ∈ positiveSimpleRoots R h₀)
    (hbS : b ∈ span ℝ S) : b ∈ S := by
  by_contra hn
  have hli := linearIndependent_positiveSimpleRoots hR hh₀
  have himage : (fun x : positiveSimpleRoots R h₀ => (x : E)) ''
      {x : positiveSimpleRoots R h₀ | (x : E) ∈ S} = S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨⟨y, hS hy⟩, hy, rfl⟩
  have h := hli.notMem_span_image (s := {x : positiveSimpleRoots R h₀ | (x : E) ∈ S})
    (x := ⟨b, hb⟩) hn
  rw [himage] at h
  exact h hbS

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Every face of the closed chamber is nonempty. -/
theorem exists_isSimpleFacePoint (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0)
    {S : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) : ∃ x, IsSimpleFacePoint R h₀ S x := by
  obtain ⟨x, hx⟩ := exists_inner_values (linearIndependent_positiveSimpleRoots hR hh₀)
    (fun b => if (b : E) ∈ S then 0 else 1)
  refine ⟨x, fun b hb => ?_, fun b hb hbS => ?_⟩
  · have := hx ⟨b, hS hb⟩
    simpa [hb] using this
  · have := hx ⟨b, hb⟩
    simp only [hbS, ite_false] at this
    rw [this]
    exact one_pos

omit [FiniteDimensional ℝ E] in
/-- A face is open in the subspace orthogonal to its type. -/
theorem isSimpleFacePoint_add_smul {S : Set E} {x z : E} (hx : IsSimpleFacePoint R h₀ S x)
    (hz : ∀ b ∈ S, ⟪b, z⟫ = 0) : ∃ t : ℝ, 0 < t ∧ IsSimpleFacePoint R h₀ S (x + t • z) := by
  obtain ⟨t, ht, hpt⟩ := exists_pos_perturbation (positiveSimpleRoots R h₀) x z
  refine ⟨t, ht, fun b hb => ?_, fun b hb hbS => (hpt b hb).1 (hx.2 b hb hbS)⟩
  rw [inner_add_right, real_inner_smul_right, hx.1 b hb, hz b hb, mul_zero, add_zero]

omit [FiniteDimensional ℝ E] in
/-- Two linear maps that agree on a face agree on the subspace orthogonal to its type. -/
theorem eq_of_eq_on_isSimpleFacePoint {F : Type*} [AddCommGroup F] [Module ℝ F]
    (f g : E →ₗ[ℝ] F) {S : Set E} {x : E} (hx : IsSimpleFacePoint R h₀ S x)
    (hfg : ∀ y, IsSimpleFacePoint R h₀ S y → f y = g y) {z : E} (hz : ∀ b ∈ S, ⟪b, z⟫ = 0) :
    f z = g z := by
  obtain ⟨t, ht, hxt⟩ := isSimpleFacePoint_add_smul hx hz
  have h₁ := hfg _ hxt
  rw [map_add, map_add, hfg x hx, map_smul, map_smul] at h₁
  exact smul_right_injective F ht.ne' (add_left_cancel h₁)

end FiniteDimensional

/-- **Transport of simple roots.** Let `u` be an isometry preserving `R`, and `S₁`, `S₂` sets of
simple roots, such that a root lies in the span of `S₁` exactly when its image lies in the span of
`S₂`, and `u` carries the positive roots in the span of `S₁` to positive roots. Then `u` carries
every simple root in the span of `S₁` into `S₂`. -/
theorem apply_mem_of_mem_span_iff [FiniteDimensional ℝ E] (hR : IsRootSet R)
    (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0) (u : E ≃ₗᵢ[ℝ] E) (huR : ∀ β ∈ R, u.symm β ∈ R)
    {S₁ S₂ : Set E} (hS₂ : S₂ ⊆ positiveSimpleRoots R h₀)
    (hspan : ∀ β ∈ R, β ∈ span ℝ S₁ ↔ u β ∈ span ℝ S₂)
    (hpos : ∀ β ∈ posSet R h₀, β ∈ span ℝ S₁ → u β ∈ posSet R h₀)
    {b : E} (hb : b ∈ positiveSimpleRoots R h₀) (hbS : b ∈ span ℝ S₁) : u b ∈ S₂ := by
  have hbpos : b ∈ posSet R h₀ := (Finset.mem_filter.mp hb).1
  have hbR : b ∈ R := (mem_posSet_iff.mp hbpos).1
  have hub : u b ∈ posSet R h₀ := hpos b hbpos hbS
  have hubspan : u b ∈ span ℝ S₂ := (hspan b hbR).mp hbS
  obtain ⟨z, hz⟩ := exists_isSimpleFacePoint hR hh₀ hS₂
  -- the preimage of a positive root in the span of `S₂` is a positive root in the span of `S₁`
  have hpre (p : E) (hp : p ∈ posSet R h₀) (hps : p ∈ span ℝ S₂) :
      u.symm p ∈ posSet R h₀ ∧ u.symm p ∈ span ℝ S₁ := by
    have hpR : p ∈ R := (mem_posSet_iff.mp hp).1
    have hs : u.symm p ∈ span ℝ S₁ := by
      rw [hspan _ (huR p hpR), LinearIsometryEquiv.apply_symm_apply]
      exact hps
    refine ⟨?_, hs⟩
    rcases mem_posSet_or_neg_mem_posSet hR hh₀ (huR p hpR) with h | h
    · exact h
    · exfalso
      have h' := hpos _ h ((Submodule.neg_mem_iff _).mpr hs)
      rw [map_neg, LinearIsometryEquiv.apply_symm_apply] at h'
      have h1 := (mem_posSet_iff.mp h').2
      have h2 := (mem_posSet_iff.mp hp).2
      rw [inner_neg_left] at h1
      linarith
  have hsimple : u b ∈ positiveSimpleRoots R h₀ := by
    refine Finset.mem_filter.mpr ⟨hub, ?_⟩
    rintro ⟨p, hp, q, hq, hpq⟩
    have hz0 : ⟪u b, z⟫ = 0 := inner_eq_zero_of_mem_span hz.1 hubspan
    have hp0 := inner_nonneg_of_isSimpleFacePoint hz hp
    have hq0 := inner_nonneg_of_isSimpleFacePoint hz hq
    rw [hpq, inner_add_left] at hz0
    have hps : p ∈ span ℝ S₂ := hp0.2 (by linarith [hp0.1, hq0.1])
    have hqs : q ∈ span ℝ S₂ := hq0.2 (by linarith [hp0.1, hq0.1])
    have hb' : b = u.symm p + u.symm q := by
      rw [← map_add, ← hpq, LinearIsometryEquiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hb).2
      ⟨u.symm p, (hpre p hp hps).1, u.symm q, (hpre q hq hqs).1, hb'⟩
  exact mem_of_mem_span_positiveSimpleRoots hR hh₀ hS₂ hsimple hubspan

/-- **Nonnegativity of the inverse Cartan matrix.** A vector in the span of a set `S` of simple
roots which has nonnegative inner product with every root of `S` has nonpositive inner product
with every other simple root. -/
theorem inner_nonpos_of_mem_span (hR : IsRootSet R) (hh₀ : ∀ x ∈ R, ⟪x, h₀⟫ ≠ 0)
    {S : Set E} (hS : S ⊆ positiveSimpleRoots R h₀) {e : E} (he : e ∈ span ℝ S)
    (hnn : ∀ b ∈ S, 0 ≤ ⟪b, e⟫) {b' : E} (hb' : b' ∈ positiveSimpleRoots R h₀)
    (hb'S : b' ∉ S) : ⟪b', e⟫ ≤ 0 := by
  let T : Finset E := (positiveSimpleRoots R h₀).filter (· ∈ S)
  have hTS : ((T : Set E)) = S := by
    ext y
    simp only [T, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  let v : T → E := fun x => (x : E)
  have hli : LinearIndependent ℝ v := by
    have h := linearIndependent_positiveSimpleRoots hR hh₀
    exact h.comp (fun x : T => (⟨(x : E), (Finset.mem_filter.mp x.2).1⟩ :
      positiveSimpleRoots R h₀)) (fun x y hxy => Subtype.ext
        (congrArg (fun p : positiveSimpleRoots R h₀ => (p : E)) hxy))
  have hrange : Set.range v = S := by
    rw [← hTS]
    ext y
    simp [v]
  rw [← hrange] at he
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp he
  have hobt : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0 := fun i j hij =>
    positiveSimpleRoots_inner_nonpos hR hh₀ (Finset.mem_filter.mp i.2).1
      (Finset.mem_filter.mp j.2).1 (fun h => hij (Subtype.ext h))
  have hc0 := coeff_nonneg_of_obtuse hli hobt c (fun j => by
    rw [hc]
    exact hnn _ (Finset.mem_filter.mp j.2).2)
  rw [← hc, inner_sum]
  refine Finset.sum_nonpos fun j _ => ?_
  rw [real_inner_smul_right]
  refine mul_nonpos_of_nonneg_of_nonpos (hc0 j) ?_
  exact positiveSimpleRoots_inner_nonpos hR hh₀ hb' (Finset.mem_filter.mp j.2).1
    (fun h => hb'S (h ▸ (Finset.mem_filter.mp j.2).2))

end Langlands.GMFamily
