import Langlands.Endoscopy.Weighted.RelativeWeight
import Langlands.Endoscopy.Weighted.FaceDescentProof
import Langlands.Endoscopy.Weighted.FaceExpansionProof
import Langlands.Endoscopy.Weighted.ProjectedChambersProof
import Langlands.Endoscopy.Weighted.InnerOrbitProof
import Langlands.LinearAlgebra.GMFamiliesFaces

/-! # Descent with independent ambient and centralizer heights: proof

The four parts of `RelativeWeightStatement` are proved separately. The
expansion combines the projected heights of `projectedChambers`, the
separating functions of `faceExpansion` and the descent of `faceDescent`.
Translation invariance follows from `retainedTranslation`, and restriction
compares the retained weights term by term. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ChamberWeight
open GMFamily Classical Unramified
universe e

namespace RelativeWeight

variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The chosen chamber above a face is a chamber containing the face. -/
theorem chamberAbove_spec {R Q : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R)
    (hQ : Q ∈ faces R a) : chamberAbove R a Q ∈ parabolics R a ∧ Q ⊆ chamberAbove R a Q := by
  unfold chamberAbove
  apply Classical.epsilon_spec (p := fun P => P ∈ parabolics R a ∧ Q ⊆ P)
  obtain ⟨x, hx, rfl⟩ := (Finset.mem_filter.mp hQ).2
  exact exists_parabolic_posSet_subset hR hx

/-- The expansion from projected chambers, face descent and face expansion. -/
theorem relativeExpansion_of (proj : ProjectedChambersStatement.{e})
    (desc : FaceDescentStatement.{e}) (expand : FaceExpansionStatement.{e}) :
    RelativeExpansionStatement.{e} := by
  intro E _ _ _ R' R b a hR' hb hR ha hle align
  obtain ⟨f, hf⟩ := expand.2 E R' b hR' hb
  refine ⟨f, hf, ?_⟩
  intro D K H hK hH Ω _ β α c hc t
  obtain ⟨T, hT, under, agree⟩ := proj E R' R b a hR' hb hR ha hle align H hH
  obtain ⟨k, hk⟩ := expand.1 E R' b hR' hb (K - T) ⟨K, T, hK, hT, rfl⟩
  rw [desc.2 E R' R b a hR' hb hR ha hle D f hf K T H hK hT hH under k hk Ω β α c hc t]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hV := (desc.1 E R' R b a hR' hb hR ha hle).2 D Q hQ L hL |>.1
  obtain ⟨hP, hp⟩ := chamberAbove_spec hR' hQ
  obtain ⟨hS, hs⟩ := chamberAbove_spec hR hV
  have eq : k Q = relativeChange R' R b a K H Q (D.selected Q L) := by
    rw [hk Q hQ _ hP hp, Pi.sub_apply, Submodule.coe_sub, map_sub,
      agree D Q hQ _ hP hp _ hS (Finset.Subset.trans Finset.subset_union_left hs),
      relativeChange, map_sub]
  rw [eq, relativeWeight]
  ring

/-- Translation invariance from the translation of retained weights. -/
theorem relativeTranslation_of (transl : RetainedTranslationStatement.{e}) :
    RelativeTranslationStatement.{e} := by
  intro E _ _ _ R' R b a hR' hR ha Q hQ V hV K K' H H' hH hH' d hs hp Ω _ α t f
  have hp' : (faceSpace R' b Q).starProjection (b.starProjection (d : E)) =
      (faceSpace R' b Q).starProjection (d : E) :=
    congrArg (fun g : E →L[ℝ] E => g (d : E))
      (Submodule.starProjection_comp_starProjection_of_le (faceSpace_le Q))
  have eq : relativeChange R' R b a K' H' Q V = relativeChange R' R b a K H Q V := by
    unfold relativeChange
    rw [hs _ (chamberAbove_spec hR hV).1, hp _ (chamberAbove_spec hR' hQ).1, Submodule.coe_add,
      Submodule.coe_add, map_sub, map_sub, map_add, map_add,
      show (b.orthogonalProjectionOnto (d : E) : E) = b.starProjection (d : E) from rfl,
      hp', add_sub_add_left_eq_sub]
  unfold relativeWeight
  rw [transl E R a hR ha V hV H H' hH hH' ⟨d, hs⟩ Ω α t, eq]

/-- Only the chambers above the selected centralizer face enter. -/
theorem relativeRestriction : RelativeRestrictionStatement.{e} := by
  intro E _ _ _ R' R b a hR Q V hV K H H₀ h Ω _ α t f
  obtain ⟨hS, hs⟩ := chamberAbove_spec hR hV
  have hw : retainedWeight R a H α t V = retainedWeight R a H₀ α t V := by
    unfold retainedWeight twistedWeight
    apply congrArg (Filter.limUnder _)
    funext Λ
    unfold cM
    refine Finset.sum_congr rfl fun S hS' => ?_
    simp only [heightFamily, modified,
      h _ (union_mem_parabolics hR hV hS') Finset.subset_union_left]
  rw [relativeWeight, hw, relativeChange, h _ hS hs, relativeChange]

end RelativeWeight

open RelativeWeight in
/-- MW II.1.5: descent of the modified ambient weight with independent ambient
and centralizer heights, its invariance under compatible translations and its
restriction to the chambers above the selected centralizer face. -/
theorem relativeWeightDescent : RelativeWeightStatement.{e} :=
  ⟨fun _ _ _ _ _ _ hR _ hQ => chamberAbove_spec hR hQ,
    relativeExpansion_of projectedChambers faceDescent faceExpansion,
    relativeTranslation_of retainedTranslation, relativeRestriction⟩

end Langlands.Endoscopy.Weighted.ChamberWeight
