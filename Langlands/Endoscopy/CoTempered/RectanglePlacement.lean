import Langlands.Endoscopy.CoTempered.RectangleWords
import Langlands.Representation.Classification.UniformRefinementSurvivors
import Langlands.Representation.Classification.UniformRefinementShuffleRealization

/-! # Matching rows in the uniform-target geometric lemma -/

noncomputable section

namespace Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords

open GeneralLinear Geometric Classification.ShuffleRefinement

variable {K : Type*} [Field K] {m r d : ℕ} (hr : 0 < r) (B : BlockShape (m * r))
  (hB : ∀ j, B.size j = d * r) (w : Equiv.Perm (Fin (m * r))) (S : BlockRefinement B)
  (hS : sourceLevi K B (BlockShape.uniform m r hr) w = refinedLevi K B S)
  (hw : IsMinimalRepresentative B (BlockShape.uniform m r hr) w)
  (hs : ∀ j i, r ∣ (S j).size i)

/-- Read the source blocks in reverse order, retaining the order of the
refinement pieces inside each one. -/
def placement : Fin B.length × Fin d ≃ Fin m :=
  let e : ((j : Fin B.length) × Fin (S j).length) ≃ Fin B.length × Fin d :=
    Equiv.sigmaEquivProdOfEquiv (fun j =>
      finCongr (source_length_of_dvd hr B w S hS j d (hB j) (hs j)))
  (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin d))).trans
    (e.symm.trans (refinementBlockEquiv hr B w S hS hs))

theorem placement_apply (j : Fin B.length) (i : Fin d) :
    placement hr B hB w S hS hs (j, i) =
      refinementTargetIndex hr B w S j.rev
        (Fin.cast (source_length_of_dvd hr B w S hS j.rev d (hB j.rev) (hs j.rev)).symm i) :=
  rfl

include hw in
theorem placement_mono (j : Fin B.length) :
    StrictMono (fun i => placement hr B hB w S hS hs (j, i)) := by
  intro i k hik
  change placement hr B hB w S hS hs (j, i) < placement hr B hB w S hS hs (j, k)
  rw [placement_apply, placement_apply]
  apply refinementTargetIndex_strictMono hr B w S hS hw j.rev
  exact hik

include hw in
theorem placement_label (j : Fin B.length) (i : Fin d) :
    targetBlockLabel B (BlockShape.uniform m r hr) w (placement hr B hB w S hS hs (j, i)) =
      j.rev := by
  rw [placement_apply]
  exact refinementTargetIndex_label hr B w S hS hw _ _ (hs _ _)

include hw in
/-- The placement determines the surviving minimal representative. -/
theorem eq_of_placement (v : Equiv.Perm (Fin (m * r))) (R : BlockRefinement B)
    (hR : sourceLevi K B (BlockShape.uniform m r hr) v = refinedLevi K B R)
    (hv : IsMinimalRepresentative B (BlockShape.uniform m r hr) v)
    (ht : ∀ j i, r ∣ (R j).size i)
    (he : ∀ j i, (placement hr B hB w S hS hs (j, i)).val =
      (placement hr B hB v R hR ht (j, i)).val) : w = v := by
  refine eq_of_targetBlockLabel_eq B (BlockShape.uniform m r hr) w hw hv
    (inverse_same_source_block hr B w S hS hs) (inverse_same_source_block hr B v R hR ht) ?_
  funext k
  obtain ⟨⟨j, i⟩, hk⟩ := (placement hr B hB w S hS hs).surjective k
  rw [← hk, placement_label hr B hB w S hS hw hs, Fin.ext (he j i),
    placement_label hr B hB v R hR hv ht]

include hw in
/-- If both representatives send each first entry no earlier than in the
reversed concatenation, their geometric pieces have the same index. -/
theorem eq_of_row_bounds (hd : 0 < d) (hm : B.length * d = m)
    (v : Equiv.Perm (Fin (m * r))) (R : BlockRefinement B)
    (hR : sourceLevi K B (BlockShape.uniform m r hr) v = refinedLevi K B R)
    (hv : IsMinimalRepresentative B (BlockShape.uniform m r hr) v)
    (ht : ∀ j i, r ∣ (R j).size i)
    (hs₀ : ∀ j, d * j.val ≤ (placement hr B hB w S hS hs (j, ⟨0, hd⟩)).val)
    (ht₀ : ∀ j, d * j.val ≤ (placement hr B hB v R hR ht (j, ⟨0, hd⟩)).val) :
    w = v := by
  refine eq_of_placement hr B hB w S hS hw hs v R hR hv ht fun j i => ?_
  exact (shuffle_forced hd hm _ (placement_mono hr B hB w S hS hw hs) hs₀ j i).trans
    (shuffle_forced hd hm _ (placement_mono hr B hB v R hR hv ht) ht₀ j i).symm

end Langlands.Endoscopy.CoTempered.MixedOperators.RectangleWords
