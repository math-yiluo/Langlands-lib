import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTwistSpan

/-! # Spanning the split part by signed central cocharacters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits
open scoped _root_.Matrix Classical

variable {n : ℕ} {κ : Kind} {L : Levi κ n}

/-- The signed characteristic function of the two values `t` and `-t`. -/
def signedSlice (t u : ℝ) : ℤ :=
  (if t = u then 1 else 0) - (if t = -u then 1 else 0)

theorem signedSlice_neg (t u : ℝ) : signedSlice t (-u) = -signedSlice t u := by
  simp [signedSlice, neg_sub]

private theorem middle_fixed (i : Coord κ n) (hi : ¬ i.val < n) (hj : ¬ i.rev.val < n) :
    κ ≠ .linear ∧ i.rev = i := by
  have h := i.isLt
  rw [Fin.val_rev] at hj
  constructor
  · rintro rfl
    exact hi h
  · apply Fin.ext
    rw [Fin.val_rev]
    cases κ <;> simp only [Kind.dim] at * <;> omega

def sliceVector (d : Coord κ n → ℝ) (t : ℝ) : Lattice n :=
  fun i => signedSlice t (d (left κ i))

theorem exponent_sliceVector {d : Coord κ n → ℝ}
    (hr : κ ≠ .linear → ∀ i, d i.rev = -d i) (t : ℝ) (i : Coord κ n) :
    exponent κ (sliceVector d t) i = signedSlice t (d i) := by
  rcases coord_cases κ i with ⟨j, rfl⟩ | ⟨hk, j, rfl⟩ | ⟨hi, hj⟩
  · rw [exponent_left]; rfl
  · rw [exponent_rev_left κ hk, hr hk, signedSlice_neg]; rfl
  · obtain ⟨hk, hm⟩ := middle_fixed i hi hj
    have he := hr hk i
    rw [hm] at he
    rw [exponent_middle κ _ _ hi hj, signedSlice, ← he, sub_self]

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R}

local notation "Mat" => Matrix (Coord κ n) (Coord κ n) K

/-- An occurring Lie entry of level zero has weight zero on the entire split part. -/
theorem HasEntry.equal_of_level (h : AtLevel L S) {i j : Coord κ n} (hij : HasEntry R i j)
    (he : exponent κ L.level i = exponent κ L.level j)
    {X : S.splitPart} (hd : Matrix.IsDiag (X : Mat)) :
    (X : Mat) i i = (X : Mat) j j := by
  obtain ⟨γ, hg, hw⟩ := hij.weight S
  have hd₀ : Matrix.IsDiag (S.regularElement : Mat) := by
    change Matrix.IsDiag S.regular
    rw [show S.regular = _ from h, splitMatrix]
    exact Matrix.isDiag_diagonal _
  have hzero : γ S.regularElement = 0 := by
    apply (algebraMap ℝ K).injective
    rw [← hw _ hd₀, map_zero]
    change S.regular i i - S.regular j j = 0
    rw [show S.regular = _ from h, splitMatrix, Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_eq, he, sub_self]
  have hz : γ = 0 := by
    by_contra hn
    exact S.isRoot_apply_regularElement_ne_zero ⟨hn, hg⟩ hzero
  exact sub_eq_zero.mp (by rw [hw _ hd, hz, LinearMap.zero_apply, map_zero])

namespace RootModel

variable (h : RootModel L S)

include h in
theorem slice_mem {X : S.splitPart} {d : Coord κ n → ℝ}
    (hd : (X : Mat) = Matrix.diagonal fun i => algebraMap ℝ K (d i))
    (hr : κ ≠ .linear → ∀ i, d i.rev = -d i)
    (t : ℝ) (hg : L.galois.act (sliceVector d t) = sliceVector d t) :
    sliceVector d t ∈ L.splitCenter := by
  have hd' : Matrix.IsDiag (X : Mat) := hd.symm ▸ Matrix.isDiag_diagonal _
  have eq {i j : Coord κ n} (hij : HasEntry R i j)
      (he : exponent κ L.level i = exponent κ L.level j) :
      exponent κ (sliceVector d t) i = exponent κ (sliceVector d t) j := by
    have hh := hij.equal_of_level h.level he hd'
    rw [hd, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hh
    rw [exponent_sliceVector hr, exponent_sliceVector hr, (algebraMap ℝ K).injective hh]
  refine ⟨hg, fun r hr' => ?_⟩
  obtain ⟨hr, hz⟩ := Finset.mem_filter.mp hr'
  rcases Coroot.positive_iff.mp hr with
    ⟨i,j,hij,rfl⟩ | ⟨hk,i,j,hij,rfl⟩ | ⟨hk,i,rfl⟩ | ⟨hk,i,rfl⟩
  · simp only [sub_dotProduct, axis, single_dotProduct, one_mul, sub_eq_zero] at hz ⊢
    simpa only [exponent_left] using eq (h.entries.diff i j hij) (by rwa [exponent_left, exponent_left])
  · simp only [add_dotProduct, axis, single_dotProduct, one_mul, ← eq_neg_iff_add_eq_zero] at hz ⊢
    simpa only [exponent_left, exponent_rev_left κ hk] using
      eq (h.entries.sum hk i j hij) (by rwa [exponent_left, exponent_rev_left κ hk])
  · obtain ⟨m, hm, hm', he⟩ := h.entries.short hk
    simp only [add_dotProduct, axis, single_dotProduct, one_mul] at hz ⊢
    have h₀ := eq (he i) (by
      rw [exponent_left, exponent_middle κ _ m (not_lt.mpr hm) (not_lt.mpr hm')]
      omega)
    rw [exponent_left, exponent_middle κ _ m (not_lt.mpr hm) (not_lt.mpr hm')] at h₀
    omega
  · have hn : κ ≠ .linear := by simp [hk]
    simp only [axis, single_dotProduct, one_mul] at hz ⊢
    have h₀ := eq (h.entries.long hk i) (by
      rw [exponent_left, exponent_rev_left κ hn, hz, neg_zero])
    rw [exponent_left, exponent_rev_left κ hn] at h₀
    omega

private theorem slice_sum (s : Finset ℝ) (u : ℝ) (hu : u ∈ s) (hn : -u ∈ s) :
    ∑ t ∈ s, (t / 2) * (signedSlice t u : ℝ) = u := by
  simp [signedSlice, mul_sub, Finset.sum_sub_distrib, hu, hn]
  ring

/-- An analytic split diagonal satisfying opposition in the non-linear cases
and descent of its signed slices. -/
def SplitShape (L : Levi κ n) (S : ParabolicPair R) : Prop :=
  ∀ X : S.splitPart, ∃ d : Coord κ n → ℝ,
    (X : Mat) = Matrix.diagonal (fun i => algebraMap ℝ K (d i)) ∧
    (κ ≠ .linear → ∀ i, d i.rev = -d i) ∧
    ∀ t, L.galois.act (sliceVector d t) = sliceVector d t

theorem spans (hs : SplitShape L S) : h.matrices.Spans := by
  apply top_unique
  intro X _
  obtain ⟨d, hd, hr, hg⟩ := hs X
  let y (t : ℝ) : L.splitCenter := ⟨_, h.slice_mem hd hr t (hg t)⟩
  let s := Finset.univ.image d ∪ Finset.univ.image (fun i => -d i)
  have he : X = ∑ t ∈ s, (t / 2) • h.matrices.eval (y t).val := by
    apply Subtype.ext
    rw [hd, Submodule.coe_sum]
    ext i j
    simp only [Matrix.sum_apply, Submodule.coe_smul_of_tower, Matrix.smul_apply,
      h.matrices.coe_eval (y _).property, splitMatrix]
    by_cases hij : i = j
    · subst j
      have hp : d i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem d (Finset.mem_univ i))
      have hn : -d i ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun j => -d j) (Finset.mem_univ i))
      simp only [Matrix.diagonal_apply_eq, y, exponent_sliceVector hr, Algebra.smul_def,
        ← map_mul, ← map_sum, slice_sum s (d i) hp hn]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [he]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨y t, rfl⟩)

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
