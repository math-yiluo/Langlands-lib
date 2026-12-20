import Langlands.Endoscopy.Weighted.WeightHullProof
import Langlands.Endoscopy.Weighted.CentralizerDescent
import Langlands.Endoscopy.Weighted.TwistedWeightLimitProof
import Langlands.LinearAlgebra.GMFamilySplittingDisplacement

/-! # Splitting the volume of a sum of orthogonal sets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Filter Classical
open scoped _root_.Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A single displacement choosing the two parabolics simultaneously for all
complementary pairs. This choice can be made before evaluating either height. -/
structure SplittingFaces (R : Finset E) (a : Submodule ℝ E) where
  ξ : relativeSpace R a
  reg : RegularDisplacement R a ξ.val

namespace SplittingFaces

variable {R : Finset E} {a : Submodule ℝ E}

theorem nonempty (hR : IsRootSet R) (ha : IsLeviSpace R a) : Nonempty (SplittingFaces R a) := by
  obtain ⟨p, hp⟩ := exists_regular_point R a
  have hP : posSet R p ∈ parabolics R a := mem_parabolics_iff.mpr ⟨p, hp, rfl⟩
  obtain ⟨ξ, hξ, _⟩ := exists_generic_displacement hR ha hP
  exact ⟨⟨ξ, hξ⟩⟩

/-- The two parabolics used for a term of the splitting formula. -/
def pair (D : SplittingFaces R a) (L₁ L₂ : Submodule ℝ E) : Finset E × Finset E :=
  splittingSection R D.ξ.val L₁ L₂

/-- For contributing pairs the chosen faces have exactly the indicated Levi spaces. -/
theorem faces (D : SplittingFaces R a) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {L₁ L₂ : Submodule ℝ E} (h₁ : L₁ ∈ leviSpaces R a) (h₂ : L₂ ∈ leviSpaces R a)
    (hd : dCoeff R a L₁ L₂ ≠ 0) :
    (D.pair L₁ L₂).1 ∈ GMFamily.faces R a ∧ faceSpace R a (D.pair L₁ L₂).1 = L₁ ∧
    (D.pair L₁ L₂).2 ∈ GMFamily.faces R a ∧ faceSpace R a (D.pair L₁ L₂).2 = L₂ := by
  obtain ⟨x, y, hx, hy, he, hu⟩ := exists_unique_splitting_points hR ha h₁ h₂ hd D.ξ
  obtain ⟨hX, hY⟩ := D.reg _ h₁ _ h₂ hd x y hx hy he
  obtain ⟨hl, hL⟩ := (mem_leviSpaces_iff hR ha L₁).mp h₁
  obtain ⟨hk, hK⟩ := (mem_leviSpaces_iff hR ha L₂).mp h₂
  rw [pair, splittingSection_eq_of_unique hx hy he hu]
  exact ⟨mem_faces_iff.mpr ⟨x, hl hx.1, rfl⟩,
    (faceSpace_posSet_eq hR ha (hl hx.1)).trans (leviSpaceOf_eq_of_isRegular hL hX),
    mem_faces_iff.mpr ⟨y, hk hy.1, rfl⟩,
    (faceSpace_posSet_eq hR ha (hk hy.1)).trans (leviSpaceOf_eq_of_isRegular hK hY)⟩

variable {H K : Finset E → a}

theorem positive_add (hH : IsPositiveOrthogonalSet R a H) (hK : IsPositiveOrthogonalSet R a K) :
    IsPositiveOrthogonalSet R a (H + K) := by
  intro P hP Q hQ v hadj
  obtain ⟨r, hr, he⟩ := hH P hP Q hQ v hadj
  obtain ⟨s, hs, hf⟩ := hK P hP Q hQ v hadj
  refine ⟨r + s, add_nonneg hr hs, ?_⟩
  rw [add_smul, ← he, ← hf, Pi.add_apply, Pi.add_apply]
  abel

private theorem tendsto_face (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Q : Finset E} (hQ : Q ∈ GMFamily.faces R a) (hH : IsPositiveOrthogonalSet R a (-H)) :
    Tendsto (cQM R a (heightFamily a H) Q) (𝓝[{Λ | OffWalls R a Λ}] 0)
      (𝓝 (leviFaceWeight R a (faceSpace R a Q) (-H) Q : ℂ)) := by
  rw [leviFaceWeight_eq_twistedWeight weightHull hR ha hQ hH]
  have hr := isRootSet_leviRoots hR hQ
  have hl := isLeviSpace_leviRoots_of_mem_faces hR ha hQ
  have ht := ((twistedWeightLimit _ _ hr hl).2 (fun S => H (Q ∪ S))
    (isPositiveOrthogonalSet_face hR hQ hH)).2.1
  exact ht.mono_left (nhdsWithin_mono _ fun _ hΛ _ hS =>
    theta_ne_zero_of_offWalls hr hl (Finset.filter_subset _ _) hS hΛ)

omit [FiniteDimensional ℝ E] in
private theorem continuous_height (H : Finset E → a) (P : Finset E) :
    Continuous (heightFamily a H P) := by
  unfold heightFamily
  fun_prop

omit [FiniteDimensional ℝ E] in
private theorem height_add (H K : Finset E → a) :
    heightFamily a (H + K) = familyMul a (heightFamily a H) (heightFamily a K) := by
  funext S Λ
  simp only [heightFamily, Pi.add_apply, map_add, Complex.ofReal_add, mul_add, neg_add,
    Complex.exp_add, familyMul]

/-- The volume of the projected hull for the total height splits with Arthur's
Jacobian, using the two faces selected by the same displacement in every term. -/
theorem weight_add (D : SplittingFaces R a) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hH : IsPositiveOrthogonalSet R a (-H)) (hK : IsPositiveOrthogonalSet R a (-K)) :
    (projectedWeight (relativeSpace R a)
      (fun P : parabolics R a => (↑(-(H + K) P.val) : E)) : ℂ) =
    ∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a, (dCoeff R a L₁ L₂ : ℂ) *
      (leviFaceWeight R a L₁ (-H) (D.pair L₁ L₂).1 : ℂ) *
      (leviFaceWeight R a L₂ (-K) (D.pair L₁ L₂).2 : ℂ) := by
  have hp : IsPositiveOrthogonalSet R a (-(H + K)) := by
    rw [neg_add]
    exact positive_add hH hK
  rw [← weightHull _ _ hR ha _ hp]
  let U : Set (StrongDual ℝ a) := {Λ | OffWalls R a Λ}
  have : (𝓝[U] (0 : StrongDual ℝ a)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((dense_offWalls (R := R) (a := a)) 0)
  have ht : Tendsto (cM R a (heightFamily a (H + K))) (𝓝[U] 0)
      (𝓝 (twistedWeight R a (H + K))) :=
    ((twistedWeightLimit R a hR ha).2 _ hp).2.1.mono_left
      (nhdsWithin_mono _ fun _ hΛ _ hS => theta_ne_zero_of_offWalls hR ha subset_rfl hS hΛ)
  let F := fun (L₁ L₂ : Submodule ℝ E) (Λ : StrongDual ℝ a) => (dCoeff R a L₁ L₂ : ℂ) *
    cQM R a (heightFamily a H) (D.pair L₁ L₂).1 Λ *
    cQM R a (heightFamily a K) (D.pair L₁ L₂).2 Λ
  have he : cM R a (heightFamily a (H + K)) =ᶠ[𝓝[U] 0]
      (fun Λ => ∑ L₁ ∈ leviSpaces R a, ∑ L₂ ∈ leviSpaces R a, F L₁ L₂ Λ) := by
    rw [height_add]
    filter_upwards [self_mem_nhdsWithin] with Λ hΛ
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ a).surjective Λ
    exact alternateSplitting_of_offWalls hR ha (isFamily_heightFamily hH)
      (isFamily_heightFamily hK) (continuous_height H) (continuous_height K) D.ξ D.reg (y := y) hΛ
  refine tendsto_nhds_unique (ht.congr' he) (tendsto_finsetSum _ fun L₁ h₁ =>
    tendsto_finsetSum _ fun L₂ h₂ => ?_)
  by_cases hd : dCoeff R a L₁ L₂ = 0
  · simp [F, hd]
  obtain ⟨hQ, hL, hQ', hL'⟩ := D.faces hR ha h₁ h₂ hd
  have t₁ := tendsto_face hR ha hQ hH
  have t₂ := tendsto_face hR ha hQ' hK
  rw [hL] at t₁
  rw [hL'] at t₂
  exact (tendsto_const_nhds.mul t₁).mul t₂

end SplittingFaces
end Langlands.Endoscopy.Weighted
