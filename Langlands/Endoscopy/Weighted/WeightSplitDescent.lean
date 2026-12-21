import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.Endoscopy.Weighted.CentralizerDescent

/-! # Splitting and descent of a weight to a centralizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily
open scoped RealInnerProductSpace
open Classical

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The positive roots of the root set `R` of a centralizer that lie in the face `Q` of the
ambient arrangement: for `Q = posSet R' q` and `R ⊆ R'` this is the face `posSet R q`. -/
def centralizerFace (R Q : Finset E) : Finset E :=
  R.filter (· ∈ Q)

/-- The right side of Waldspurger's decomposition of a weight at a point of the centralizer
(Waldspurger 2009, §6.9, p. 1807): the sum over the faces `Q` of the ambient arrangement
`(R', b)` of the descent of the centralizer weight to the Levi component of `Q`, at the heights
`S ↦ H (Q' ∪ S)` of the centralizer face `Q'` attached to `Q`, times `u_Q` at the height of `K`
at `Q`. The offsets `ξ Q` select the faces in the descent formula. -/
def splitDescentWeight (R' R : Finset E) (b a : Submodule ℝ E) (ξ : Finset E → E)
    (H : Finset E → a) (K : Finset E → b) : ℂ :=
  ∑ Q ∈ faces R' b,
    descentWeight (leviRoots R (centralizerFace R Q)) b (centralSpace (leviRoots R' Q)) a (ξ Q)
        (fun S => H (centralizerFace R Q ∪ S)) *
      splittingFunction R' b Q (faceHeight R' b K Q)

variable {R' R : Finset E} {b a : Submodule ℝ E}

omit [FiniteDimensional ℝ E] in
theorem centralizerFace_posSet (hRR' : R ⊆ R') (q : E) :
    centralizerFace R (posSet R' q) = posSet R q := by
  ext r
  simp only [centralizerFace, Finset.mem_filter, mem_posSet]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hRR' h.1, h.2⟩⟩

omit [FiniteDimensional ℝ E] in
theorem leviRoots_posSet_subset (hR' : IsRootSet R') (hR : IsRootSet R) (hRR' : R ⊆ R')
    (q : E) : leviRoots R (posSet R q) ⊆ leviRoots R' (posSet R' q) := by
  intro r hr
  rw [mem_leviRoots_posSet hR] at hr
  rw [mem_leviRoots_posSet hR']
  exact ⟨hRR' hr.1, hr.2⟩

omit [FiniteDimensional ℝ E] in
theorem centralSpace_anti {S T : Finset E} (h : S ⊆ T) : centralSpace T ≤ centralSpace S :=
  le_iInf₂ fun r hr => iInf₂_le r (h hr)

/-- Heights lying under centralizer heights restrict to the Levi components of a face `Q` of the
ambient arrangement and of the attached centralizer face. -/
theorem heightsUnder_face (hR' : IsRootSet R') (hR : IsRootSet R) (hRR' : R ⊆ R')
    (hba : b ≤ a) {H' : Finset E → b} {H : Finset E → a} (hunder : HeightsUnder R' R b a H' H)
    {q : E} (hq : q ∈ b) :
    HeightsUnder (leviRoots R' (posSet R' q)) (leviRoots R (posSet R q)) b a
      (fun S => H' (posSet R' q ∪ S)) (fun S => H (posSet R q ∪ S)) := by
  intro h hh S hS hsub
  obtain ⟨t, ht, hsign⟩ := exists_pos_perturb R' q h
  have hreg : IsRegular R' b (q + t • h) := by
    refine ⟨b.add_mem hq (b.smul_mem t hh.1), fun r hr hr0 => ?_⟩
    rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
    · exact ((hsign r hr).2 hn).ne
    · rw [inner_add_right, real_inner_smul_right, hz, zero_add]
      exact mul_ne_zero ht.ne' (hh.2 r ((mem_leviRoots_posSet hR').mpr ⟨hr, hz⟩) hr0)
    · exact ((hsign r hr).1 hp).ne'
  have hpos : posSet R' (q + t • h) = posSet R' q ∪ posSet (leviRoots R' (posSet R' q)) h := by
    ext r
    simp only [Finset.mem_union, mem_posSet, mem_leviRoots_posSet hR']
    by_cases hr : r ∈ R'
    · simp only [hr, true_and]
      rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
      · simp [hn.not_gt, hn.ne, ((hsign r hr).2 hn).not_gt]
      · simp [hz, inner_add_right, real_inner_smul_right, ht]
      · simp [hp, (hsign r hr).1 hp]
    · simp [hr]
  have hQ' : posSet R q ∈ faces R a := mem_faces_iff.mpr ⟨q, hba hq, rfl⟩
  have hS' : posSet R q ∪ S ∈ parabolics R a := union_mem_parabolics hR hQ' hS
  have hsub' : posSet R (q + t • h) ⊆ posSet R q ∪ S := by
    intro r hr
    obtain ⟨hrR, hrp⟩ := mem_posSet.mp hr
    rcases lt_trichotomy ⟪r, q⟫ 0 with hn | hz | hp
    · exact absurd hrp ((hsign r (hRR' hrR)).2 hn).not_gt
    · refine Finset.mem_union_right _ (hsub (mem_posSet.mpr ⟨(mem_leviRoots_posSet hR).mpr
        ⟨hrR, hz⟩, ?_⟩))
      rw [inner_add_right, real_inner_smul_right, hz, zero_add] at hrp
      exact pos_of_mul_pos_right hrp ht.le
    · exact Finset.mem_union_left _ (mem_posSet.mpr ⟨hrR, hp⟩)
  have key := hunder (q + t • h) hreg _ hS' hsub'
  rw [hpos] at key
  exact key

theorem isOrthogonalHeights_of_neg {H : Finset E → a} (hH : IsPositiveOrthogonalSet R a (-H)) :
    IsOrthogonalHeights R a H := by
  intro S hS S' hS' v hv
  obtain ⟨r, -, hr⟩ := hH S hS S' hS' v hv
  refine ⟨-r, ?_⟩
  simp only [Pi.neg_apply] at hr
  rw [neg_smul, ← hr]
  abel

/-- **Waldspurger 2009, §6.9, decomposition of the weight (p. 1807), Euclidean form.** Let `R'`
be the roots of the ambient group with Levi space `b = 𝔞_M`, and `R ⊆ R'` those of the
centralizer with Levi space `a = 𝔞_{M'} ⊇ b`. If the heights `H'` lie under the centralizer
heights `H` and `K` is an orthogonal set, the weight of `H' + K` is
`∑_{Q ∈ 𝓕(M)} ∑_{S'} d^Q_{M'}(M, S') v^{S'}_{M'}(H) u_Q(K_Q)` (`splitDescentWeight`). This follows
from formula 4.7(4) (`SplittingAtZeroStatement`) and the descent formula for each face. -/
theorem twistedWeight_add_eq_splitDescentWeight (hS : SplittingAtZeroStatement.{u})
    (hW : WeightHullStatement.{u}) (hP : WeightProjectionStatement.{u})
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hRR' : R ⊆ R') (hba : b ≤ a) {H' : Finset E → b} {H : Finset E → a} {K : Finset E → b}
    (hH' : IsPositiveOrthogonalSet R' b (-H')) (hH : IsPositiveOrthogonalSet R a (-H))
    (hunder : HeightsUnder R' R b a H' H) (hK : IsOrthogonalHeights R' b K)
    {ξ : Finset E → E}
    (hξ : ∀ Q ∈ faces R' b, IsTransverseOffset (leviRoots R (centralizerFace R Q)) b a (ξ Q)) :
    twistedWeight R' b (H' + K) = splitDescentWeight R' R b a ξ H K := by
  rw [twistedWeight_add_of_splitting hS hR' hb (isOrthogonalHeights_of_neg hH') hK]
  unfold splitDescentWeight
  refine Finset.sum_congr rfl fun Q hQ => ?_
  congr 1
  have hξQ := hξ Q hQ
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hQ
  rw [centralizerFace_posSet hRR'] at hξQ ⊢
  have hQ' : posSet R q ∈ faces R a := mem_faces_iff.mpr ⟨q, hba hq, rfl⟩
  exact twistedWeight_eq_sum_descent hW hP (isRootSet_leviRoots hR' hQ)
    (isLeviSpace_leviRoots_of_mem_faces hR' hb hQ) (isRootSet_leviRoots hR hQ')
    (isLeviSpace_leviRoots_of_mem_faces hR ha hQ') hba
    (centralSpace_anti (leviRoots_posSet_subset hR' hR hRR' q))
    (isPositiveOrthogonalSet_face hR' hQ hH') (isPositiveOrthogonalSet_face hR hQ' hH)
    (heightsUnder_face hR' hR hRR' hba hunder hq) hξQ

end Langlands.Endoscopy.Weighted
