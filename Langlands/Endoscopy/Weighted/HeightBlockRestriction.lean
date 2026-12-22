import Langlands.Endoscopy.Weighted.OrdinarySplitting
import Langlands.Endoscopy.Weighted.CentralizerWeight

/-! # Successive face restrictions of a block of orbital integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Classical MeasureTheory
open scoped RealInnerProductSpace

universe u v w i
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R Q S : Finset E} {a : Submodule ℝ E}

namespace HeightBlock

/-- Lift a face in the Levi of `Q` by perturbing the direction of `Q`. -/
theorem union_mem_faces (hR : IsRootSet R) (hQ : Q ∈ faces R a)
    (hS : S ∈ faces (leviRoots R Q) a) : Q ∪ S ∈ faces R a := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  obtain ⟨s, hs, rfl⟩ := mem_faces_iff.mp hS
  obtain ⟨t, ht, hsign⟩ := exists_pos_perturb R q s
  refine mem_faces_iff.mpr ⟨q + t • s, a.add_mem hq (a.smul_mem t hs), ?_⟩
  ext r
  simp only [Finset.mem_union, mem_posSet, mem_leviRoots_posSet hR]
  by_cases hr : r ∈ R
  · simp only [hr, true_and]
    rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
    · simp [hn.not_gt, hn.ne, ((hsign r hr).2 hn).not_gt]
    · simp [hz, inner_add_right, real_inner_smul_right, ht]
    · simp [hp, (hsign r hr).1 hp]
  · simp [hr]

omit [InnerProductSpace ℝ E] in
theorem leviRoots_union (R Q S : Finset E) :
    leviRoots R (Q ∪ S) = leviRoots (leviRoots R Q) S := by
  ext r
  simp only [leviRoots, Finset.mem_filter, Finset.mem_union, not_or]
  tauto

theorem faceSpace_union (R : Finset E) (a : Submodule ℝ E) (Q S : Finset E) :
    faceSpace R a (Q ∪ S) = faceSpace (leviRoots R Q) a S := by
  unfold faceSpace
  rw [leviRoots_union]

variable [FiniteDimensional ℝ E] (B : HeightBlock.{u,v,w} a)

/-- Keep the original measures and densities, and use the heights of the
chambers extending the chosen face. -/
def restrictFace (Q : Finset E) : HeightBlock.{u,v,w} a where
  C := B.C
  X := B.X
  ν := B.ν
  f := B.f
  H c t P := B.H c t (Q ∪ P)

theorem faceTerm_eq_hull (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ faces R a) (c : B.C) (t : B.X c) :
    B.faceTerm R (faceSpace R a Q) Q c t =
      (hull (leviRoots R Q) ((B.restrictFace Q).H c t) : ℂ) * B.f c t := by
  unfold faceTerm leviFaceWeight
  rw [faceWeight_eq_projectedWeight hR ha hQ]
  rfl

theorem faceValue_eq_value (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ faces R a) :
    B.faceValue R (faceSpace R a Q) Q = (B.restrictFace Q).value (leviRoots R Q) := by
  unfold faceValue
  simp_rw [B.faceTerm_eq_hull hR ha hQ]
  rfl

theorem faceTerm_restrictFace (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ faces R a) (hS : S ∈ faces (leviRoots R Q) a) (c : B.C) (t : B.X c) :
    (B.restrictFace Q).faceTerm (leviRoots R Q) (faceSpace (leviRoots R Q) a S) S c t =
      B.faceTerm R (faceSpace R a (Q ∪ S)) (Q ∪ S) c t := by
  refine ((B.restrictFace Q).faceTerm_eq_hull (isRootSet_leviRoots hR hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ) hS c t).trans ?_
  rw [B.faceTerm_eq_hull hR ha (union_mem_faces hR hQ hS), leviRoots_union]
  simp only [restrictFace, Finset.union_assoc]

theorem faceValue_restrictFace (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hQ : Q ∈ faces R a) (hS : S ∈ faces (leviRoots R Q) a) :
    (B.restrictFace Q).faceValue (leviRoots R Q) (faceSpace (leviRoots R Q) a S) S =
      B.faceValue R (faceSpace R a (Q ∪ S)) (Q ∪ S) := by
  unfold faceValue
  refine Finset.sum_congr rfl fun c _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall (B.faceTerm_restrictFace hR ha hQ hS c))

variable {B}

theorem Admissible.restrictFace (hB : B.Admissible R) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) :
    (B.restrictFace Q).Admissible (leviRoots R Q) where
  sfinite := hB.sfinite
  positive c t hf := isPositiveOrthogonalSet_face hR hQ (hB.positive c t hf)
  integrable S hS c := by
    have hfun := funext (B.faceTerm_restrictFace hR ha hQ hS c)
    rw [hfun]
    exact hB.integrable _ (union_mem_faces hR hQ hS) c

end HeightBlock

variable [FiniteDimensional ℝ E] {ι : Type i} [Fintype ι] [PartialOrder ι] [OrderBot ι]
    {D : LeviSpaces ι E} {L K : ι} {T : LeviRootRow D L} {U : LeviRootRow D K}
    {B : HeightBlock.{u,v,w} (D.flat ⊥)} {J : ι → ℂ}

/-- A single descent computation on the larger group supplies the descents
on every intermediate Levi obtained by restricting to a face. -/
theorem LeviRootRow.Descends.restrictFace (h : T.Descends B J) (hk : K ≤ L)
    (hQ : Q ∈ faces T.R (D.flat ⊥)) (hu : U.R = leviRoots T.R Q) :
    U.Descends (B.restrictFace Q) J := by
  intro A ha S hs he
  rw [hu] at hs he ⊢
  have hQS := HeightBlock.union_mem_faces T.root hQ hs
  have he' := (HeightBlock.faceSpace_union T.R (D.flat ⊥) Q S).trans he
  rw [← he, B.faceValue_restrictFace T.root T.levi hQ hs, he']
  exact h A (ha.trans hk) _ hQS he'

end Langlands.Endoscopy.Weighted
