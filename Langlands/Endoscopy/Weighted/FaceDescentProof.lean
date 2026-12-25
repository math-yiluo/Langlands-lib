import Langlands.Endoscopy.Weighted.FaceSectionsProof
import Langlands.Endoscopy.Weighted.ModifiedProjectionProof
import Langlands.Endoscopy.Weighted.SignedProjectionProof

/-! # Centralizer descent with a change of twisted heights: proof -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Changing the twisted height adds the difference at line parameter one. -/
theorem modified_eq_add_change {b : Submodule ℝ E} {Ω : Type} [Fintype Ω]
    (K H' : Finset E → b) (β : Ω → E) (s : Ω → ℝ) :
    modified b K β s = modified b H' β s + (1 : ℝ) • (K - H') := by
  funext P
  simp only [modified, Pi.add_apply, Pi.sub_apply, one_smul]
  abel

/-- At a selected face of the support, the weight in the selected Levi roots
retains only the modifications by roots of that Levi. -/
theorem FaceSections.twistedWeight_selected (hRM : RestrictModificationStatement.{u})
    {R' R : Finset E} {b a : Submodule ℝ E}
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hba : b ≤ a) (D : FaceSections R' R b a) {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H)) {Ω : Type} [Fintype Ω] (α : Ω → E)
    (hα : ∀ i, α i ∈ R) (t : Ω → ℝ) {Q : Finset E} (hQ : Q ∈ faces R' b)
    {L : Submodule ℝ E} (hL : L ∈ D.support Q) :
    twistedWeight (leviRoots (leviRoots R (posSet R (D.x Q)))
        (descentSection (leviRoots R (posSet R (D.x Q))) b (centralSpace (leviRoots R' Q))
          (D.ξ Q) L)) a
      (fun S => modified a H α t (posSet R (D.x Q) ∪
        (descentSection (leviRoots R (posSet R (D.x Q))) b (centralSpace (leviRoots R' Q))
          (D.ξ Q) L ∪ S))) =
      retainedWeight R a H α t (D.selected Q L) := by
  have hsel := D.selected_mem_faces hR' hb hR ha hba hQ hL
  have hr := hRM E R a hR ha H hH Ω α hα t (D.selected Q L) hsel.1
  rw [retainedWeight, ← hr]
  simp only [FaceSections.selected, HeightBlock.leviRoots_union, Finset.union_assoc]

/-- The weight on a twisted face expands by descent in the centralizer Levi at
its representing point. -/
theorem FaceSections.onFace_eq_sum (hRP : RestrictProjectionStatement.{u})
    (hRM : RestrictModificationStatement.{u}) (hS : SignedDescentStatement.{u})
    {R' R : Finset E} {b a : Submodule ℝ E}
    (hR' : IsRootSet R') (hb : IsLeviSpace R' b) (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hba : b ≤ a) (D : FaceSections R' R b a) {H₀ : Finset E → b} {H : Finset E → a}
    (hH : IsPositiveOrthogonalSet R a (-H)) {Ω : Type} [Fintype Ω] (α : Ω → E)
    (hα : ∀ i, α i ∈ R) (t : Ω → ℝ) (hU : SignedUnder R' R b a H₀ (modified a H α t))
    {Q : Finset E} (hQ : Q ∈ faces R' b) :
    onFace R' b H₀ Q = ∑ L ∈ D.support Q,
      (dDescent b (centralSpace (leviRoots R' Q)) a L : ℂ) *
        retainedWeight R a H α t (D.selected Q L) := by
  have hxb := (D.represents Q hQ).1
  have hxQ := (D.represents Q hQ).2
  have hB : posSet R (D.x Q) ∈ faces R a := mem_faces_iff.mpr ⟨D.x Q, hba hxb, rfl⟩
  have hUQ : SignedUnder (leviRoots R' Q) (leviRoots R (posSet R (D.x Q))) b a
      (fun S => H₀ (Q ∪ S)) (fun S => modified a H α t (posSet R (D.x Q) ∪ S)) := by
    have h := hRP E R' R b a hR' hb hR ha hba _ _ hU (D.x Q) hxb
    simp only [] at h
    rwa [hxQ] at h
  have hdesc := hS E (leviRoots R' Q) (leviRoots R (posSet R (D.x Q))) b a
    (isRootSet_leviRoots hR' hQ) (isLeviSpace_leviRoots_of_mem_faces hR' hb hQ)
    (isRootSet_leviRoots hR hB) (isLeviSpace_leviRoots_of_mem_faces hR ha hB) hba
    (D.centers Q hQ) _ _ hUQ (D.ξ Q) (D.transverse Q hQ)
  rw [onFace, hdesc, descentWeight, FaceSections.support, Finset.sum_filter]
  refine Finset.sum_congr rfl fun L hL => ?_
  by_cases hd : dDescent b (centralSpace (leviRoots R' Q)) a L = 0
  · simp [hd]
  · simp only [ne_eq, hd, not_false_eq_true, ite_true]
    have hLs : L ∈ D.support Q := by
      simp only [FaceSections.support, Finset.mem_filter]
      exact ⟨hL, hd⟩
    exact congrArg (_ * ·) (D.twistedWeight_selected hRM hR' hb hR ha hba hH α hα t hQ hLs)

/-- The descent formula from the projection and restriction of modified
families and from signed descent. -/
theorem descendModification_of (hM : ModifiedProjectionStatement.{u})
    (hS : SignedDescentStatement.{u}) : DescendModificationStatement.{u} := by
  intro E _ _ _ R' R b a hR' hb hR ha hba D f hf K H' H hK hH' hH hunder k hk Ω _ β α c hβα t
  obtain ⟨hPM, hRP, hRM⟩ := hM
  have hU : SignedUnder R' R b a (modified b H' β (c * t)) (modified a H α t) :=
    hPM E R' R b a hR' hb hR ha hba H' H hH' hH hunder Ω β α c hβα t
  have hH₀ : SignedHeight R' b (modified b H' β (c * t)) := by
    obtain ⟨U', V', -, -, hU', hV', -, -, -, -, he, -⟩ := hU
    exact ⟨U', V', hU', hV', he⟩
  have hKs : SignedHeight R' b (K - H') := ⟨K, H', hK, hH', rfl⟩
  rw [modified_eq_add_change K H' β (c * t), hf.2.2 _ _ hH₀ hKs k hk 1]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Complex.ofReal_one, one_pow, one_mul,
    D.onFace_eq_sum hRP hRM hS hR' hb hR ha hba hH α (fun i => (hβα i).2.1) t hU hQ]

/-- The face descent statement from the two statements it combines. -/
theorem faceDescent_of (hM : ModifiedProjectionStatement.{u})
    (hS : SignedProjectionStatement.{u}) : FaceDescentStatement.{u} :=
  ⟨faceSections, descendModification_of hM hS.2⟩

/-- MW II.1.5: existence and support of face sections, and centralizer descent of the
changed modified twisted weight. -/
theorem faceDescent : FaceDescentStatement.{u} :=
  faceDescent_of modifiedProjection signedProjection

end Langlands.Endoscopy.Weighted.ChamberWeight
