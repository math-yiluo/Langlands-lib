import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamilyCoarseFamilies
import Langlands.LinearAlgebra.GMFamilyRootWalls
import Langlands.LinearAlgebra.GMFamilyAffineBases

/-! # Faces as chambers of their own spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Filter Classical
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Every face lies in a chamber: the union of the face with a chamber of its Levi component. -/
theorem exists_parabolic_of_mem_faces (hR : IsRootSet R) {Q : Finset E} (hQ : Q ∈ faces R a) :
    ∃ P ∈ parabolics R a, Q ⊆ P := by
  obtain ⟨p, hp⟩ := exists_isRegular (leviRoots R Q) a
  have hS : posSet (leviRoots R Q) p ∈ parabolics (leviRoots R Q) a :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), p, hp, rfl⟩
  exact ⟨_, union_mem_parabolics hR hQ hS, Finset.subset_union_left⟩

/-- A family takes the same value at a parameter of a face on any two chambers containing the
face (Arthur 2005, p.97). -/
theorem family_eq_of_face (hR : IsRootSet R) {c : Finset E → StrongDual ℝ a → ℂ}
    (hc : IsFamily R a c) {P P' Q : Finset E} (hP : P ∈ parabolics R a)
    (hP' : P' ∈ parabolics R a) (hQ : Q ∈ faces R a) (hQP : Q ⊆ P) (hQP' : Q ⊆ P')
    (Λ : StrongDual ℝ a) :
    c P (paramProj a (faceSpace R a Q) Λ) = c P' (paramProj a (faceSpace R a Q) Λ) := by
  obtain ⟨x, hx, rfl⟩ := mem_parabolics_iff.mp hP
  obtain ⟨y, hy, rfl⟩ := mem_parabolics_iff.mp hP'
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  refine family_eq_of_protected_signs hR hc (fun r => ⟪r, q⟫ ≠ 0) hx hy ?_ _ ?_
  · intro r hr _ hkeep
    rcases lt_or_gt_of_ne hkeep with hn | hpos
    · have hneg : -r ∈ posSet R q :=
        mem_posSet_iff.mpr ⟨hR.neg_mem hr, by rw [inner_neg_left]; linarith⟩
      have h₁ := (mem_posSet_iff.mp (hQP hneg)).2
      have h₂ := (mem_posSet_iff.mp (hQP' hneg)).2
      rw [inner_neg_left] at h₁ h₂
      nlinarith
    · have hpp : r ∈ posSet R q := mem_posSet_iff.mpr ⟨hr, hpos⟩
      exact mul_pos (mem_posSet_iff.mp (hQP hpp)).2 (mem_posSet_iff.mp (hQP' hpp)).2
  · intro r hr _ hkeep
    simp only [not_not] at hkeep
    rw [paramProj_apply_inclusion (faceSpace_le _) Λ, restrictedRoot_nested (faceSpace_le _)]
    have h0 : restrictedRoot (faceSpace R a (posSet R q)) r = 0 := by
      rw [restrictedRoot_eq_zero_iff_forall_inner]
      intro z hz
      exact ((mem_faceSpace_posSet hR a).mp hz).2 r hr hkeep
    rw [h0, map_zero, map_zero]

/-- The restriction of a family to a face does not depend on the chamber containing the face. -/
theorem famRestrict_eq_of_subset (hR : IsRootSet R) {c : Finset E → StrongDual ℝ a → ℂ}
    (hc : IsFamily R a c) {P Q : Finset E} (hP : P ∈ parabolics R a) (hQ : Q ∈ faces R a)
    (hQP : Q ⊆ P) (Λ : StrongDual ℝ a) :
    famRestrict R a c Q Λ = c P (paramProj a (faceSpace R a Q) Λ) := by
  have he : ∃ P ∈ parabolics R a, Q ⊆ P := ⟨P, hP, hQP⟩
  rw [famRestrict, dite_eq_left_of_eq_true (eq_true he)]
  exact family_eq_of_face hR hc he.choose_spec.1 hP hQ he.choose_spec.2 hQP Λ

/-- The restriction to a face of the family constant on chambers. -/
theorem famRestrict_const (hR : IsRootSet R) (φ : StrongDual ℝ a → ℂ) {Q : Finset E}
    (hQ : Q ∈ faces R a) (Λ : StrongDual ℝ a) :
    famRestrict R a (fun _ => φ) Q Λ = φ (paramProj a (faceSpace R a Q) Λ) := by
  rw [famRestrict, dite_eq_left_of_eq_true (eq_true (exists_parabolic_of_mem_faces hR hQ))]

/-- For a family, `d'_Q` is the function `d'_Q` of the family constant on chambers equal to
`d_P`, for any chamber `P ⊇ Q`. -/
theorem dPrime_eq_dPrime_const (hR : IsRootSet R) {c : Finset E → StrongDual ℝ a → ℂ}
    (hc : IsFamily R a c) {P Q : Finset E} (hP : P ∈ parabolics R a) (hQP : Q ⊆ P) :
    dPrime R a c Q = dPrime R a (fun _ => c P) Q := by
  funext Λ
  unfold dPrime
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨hf, hsub⟩ := Finset.mem_filter.mp hQ'
  rw [famRestrict_eq_of_subset hR hc hP hf (hsub.trans hQP), famRestrict_const hR _ hf]

section Reduction

variable {Q₀ : Finset E}

omit [FiniteDimensional ℝ E] in
/-- The space of a face is a Levi space. -/
theorem isLeviSpace_faceSpace (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ₀ : Q₀ ∈ faces R a) :
    IsLeviSpace R (faceSpace R a Q₀) := by
  obtain ⟨h₀, rfl⟩ := ha
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ₀
  refine ⟨q, ?_⟩
  ext x
  rw [mem_faceSpace_posSet hR]
  simp only [mem_leviSpaceOf_iff]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨fun r hr h0 => h r hr ((mem_leviSpaceOf_iff.mp hq) r hr h0), h⟩

/-- A face is a chamber of its own space. -/
theorem mem_parabolics_faceSpace (hR : IsRootSet R) (hQ₀ : Q₀ ∈ faces R a) :
    Q₀ ∈ parabolics R (faceSpace R a Q₀) := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ₀
  have hqm : q ∈ faceSpace R a (posSet R q) := (mem_faceSpace_posSet hR a).mpr ⟨hq, fun _ _ h => h⟩
  refine mem_parabolics_iff.mpr ⟨q, ⟨hqm, fun r hr hne h0 => hne ?_⟩, rfl⟩
  rw [restrictedRoot_eq_zero_iff_forall_inner]
  intro z hz
  exact ((mem_faceSpace_posSet hR a).mp hz).2 r hr h0

omit [FiniteDimensional ℝ E] in
/-- The faces of the space of `Q₀` contained in `Q₀` are the faces of `a` contained in `Q₀`. -/
theorem mem_faces_faceSpace_iff (hR : IsRootSet R) {Q : Finset E} (hQQ₀ : Q ⊆ Q₀) :
    Q ∈ faces R (faceSpace R a Q₀) ↔ Q ∈ faces R a := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp h
    exact mem_faces_iff.mpr ⟨q, faceSpace_le _ hq, rfl⟩
  · intro h
    obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp h
    have hqm : q ∈ faceSpace R a (posSet R q) :=
      (mem_faceSpace_posSet hR a).mpr ⟨hq, fun _ _ h => h⟩
    exact mem_faces_iff.mpr ⟨q, faceSpace_mono hQQ₀ hqm, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The space of a face `Q ⊆ Q₀` is the same in `a` and in the space of `Q₀`. -/
theorem faceSpace_faceSpace {Q : Finset E} (hQQ₀ : Q ⊆ Q₀) :
    faceSpace R (faceSpace R a Q₀) Q = faceSpace R a Q := by
  apply le_antisymm
  · exact inf_le_inf_right _ (faceSpace_le _)
  · exact le_inf (faceSpace_mono hQQ₀) inf_le_right

theorem restrictParam_restrictParam {b c : Submodule ℝ E} (hcb : c ≤ b) (hba : b ≤ a)
    (Λ : StrongDual ℝ a) :
    restrictParam b c (restrictParam a b Λ) = restrictParam a c Λ := by
  ext v
  rw [restrictParam_apply_inclusion hcb, restrictParam_apply_inclusion hba,
    restrictParam_apply_inclusion (hcb.trans hba)]
  rfl

/-- Projecting to `c ≤ b` inside `b` and extending back to `a` is projecting to `c` inside
`a`. -/
theorem extendParam_paramProj_restrictParam {b c : Submodule ℝ E} (hcb : c ≤ b)
    (Λ : StrongDual ℝ a) :
    extendParam b a (paramProj b c (restrictParam a b Λ)) = paramProj a c Λ := by
  ext v
  change Λ (a.orthogonalProjectionOnto ((b.orthogonalProjectionOnto
      (c.starProjection ((b.orthogonalProjectionOnto (v : E) : b) : E)) : b) : E)) =
    Λ (a.orthogonalProjectionOnto (c.starProjection (v : E)))
  have h1 : ((b.orthogonalProjectionOnto (v : E) : b) : E) = b.starProjection (v : E) := rfl
  have h2 : c.starProjection (b.starProjection (v : E)) = c.starProjection (v : E) :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hcb) _
  have h3 : ((b.orthogonalProjectionOnto (c.starProjection (v : E)) : b) : E) =
      c.starProjection (v : E) :=
    Submodule.starProjection_eq_self_iff.mpr (hcb (c.orthogonalProjectionOnto (v : E)).2)
  rw [h1, h2, h3]

omit [FiniteDimensional ℝ E] in
/-- The faces of the space of `Q₀` below `Q ⊆ Q₀` are the faces of `a` below `Q`. -/
theorem filter_faces_faceSpace (hR : IsRootSet R) {Q : Finset E} (hQQ₀ : Q ⊆ Q₀) :
    (faces R (faceSpace R a Q₀)).filter (· ⊆ Q) = (faces R a).filter (· ⊆ Q) := by
  ext Q'
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_faces_faceSpace_iff hR (h2.trans hQQ₀)).mp h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(mem_faces_faceSpace_iff hR (h2.trans hQQ₀)).mpr h1, h2⟩

/-- **Face reduction of `d'_Q`.** For faces `Q ⊆ Q₀`, the function `d'_Q` of the family constant
on chambers equal to `φ` is computed in the space of `Q₀`, for the restricted parameter and the
function `φ` composed with the extension of parameters. -/
theorem dPrime_faceSpace (hR : IsRootSet R) {Q : Finset E} (hQQ₀ : Q ⊆ Q₀)
    (φ : StrongDual ℝ a → ℂ) (Λ : StrongDual ℝ a) :
    dPrime R (faceSpace R a Q₀) (fun _ => φ ∘ extendParam (faceSpace R a Q₀) a) Q
        (restrictParam a (faceSpace R a Q₀) Λ) = dPrime R a (fun _ => φ) Q Λ := by
  unfold dPrime
  rw [filter_faces_faceSpace hR hQQ₀]
  refine Finset.sum_congr rfl fun Q' hQ' => ?_
  obtain ⟨hf, hsub⟩ := Finset.mem_filter.mp hQ'
  have hfb : Q' ∈ faces R (faceSpace R a Q₀) :=
    (mem_faces_faceSpace_iff hR (hsub.trans hQQ₀)).mpr hf
  rw [famRestrict_const hR _ hfb, famRestrict_const hR _ hf,
    faceSpace_faceSpace (hsub.trans hQQ₀), faceSpace_faceSpace hQQ₀,
    restrictParam_restrictParam (faceSpace_mono hQQ₀) (faceSpace_le _),
    restrictParam_restrictParam (faceSpace_mono (hsub.trans hQQ₀)) (faceSpace_le _),
    Function.comp_apply,
    extendParam_paramProj_restrictParam (faceSpace_mono (hsub.trans hQQ₀))]

/-- **Face reduction of the regular set.** -/
theorem primeRegular_faceSpace_iff (hR : IsRootSet R) {Q : Finset E} (hQQ₀ : Q ⊆ Q₀)
    (Λ : StrongDual ℝ a) :
    restrictParam a (faceSpace R a Q₀) Λ ∈ primeRegular R (faceSpace R a Q₀) Q ↔
      Λ ∈ primeRegular R a Q := by
  simp only [primeRegular, Set.mem_ofPred_eq]
  rw [filter_faces_faceSpace hR hQQ₀]
  refine forall₂_congr fun Q' hQ' => ?_
  obtain ⟨_, hsub⟩ := Finset.mem_filter.mp hQ'
  rw [faceSpace_faceSpace (hsub.trans hQQ₀), faceSpace_faceSpace hQQ₀,
    restrictParam_restrictParam (faceSpace_mono hQQ₀) (faceSpace_le _),
    restrictParam_restrictParam (faceSpace_mono (hsub.trans hQQ₀)) (faceSpace_le _)]

end Reduction

end Langlands.Endoscopy.Weighted
