import Langlands.MathlibBase
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- In any neighbourhood of the image of a one-point open component of a closed
subscheme, there is an affine open over which the closed subscheme is that component. -/
theorem exists_isAffineOpen_pullback_singlePointComponent
    {B D S : Scheme.{u}} (j : B ⟶ D) (i : D ⟶ S)
    [IsOpenImmersion j] [IsClosedImmersion i]
    (b : B) (hB : ∀ y : B, y = b) (V : S.Opens) (hx : i (j b) ∈ V) :
    ∃ (U : S.Opens) (_ : IsAffineOpen U) (_ : U ≤ V), i (j b) ∈ U ∧
      ∃ iU : B ⟶ U.toScheme, IsPullback j iU i U.ι := by
  have hClosed : IsClosed (i '' (Set.range j)ᶜ) :=
    i.isClosedEmbedding.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl
  let W : S.Opens := ⟨(i '' (Set.range j)ᶜ)ᶜ, hClosed.isOpen_compl⟩
  have hxW : i (j b) ∈ W := by
    rintro ⟨y, hy, he⟩
    exact hy ⟨b, (i.isClosedEmbedding.injective he).symm⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (show i (j b) ∈ V ⊓ W from ⟨hx, hxW⟩)
      (V ⊓ W).isOpen
  let U' : S.Opens := U
  have hRange : i ⁻¹ᵁ U' = j.opensRange := by
    ext y
    change i y ∈ U' ↔ y ∈ Set.range j
    constructor
    · intro hy
      by_contra h
      have hW : i y ∈ W := (hUV hy).2
      exact hW ⟨y, h, rfl⟩
    · rintro ⟨y, rfl⟩
      rw [hB y]
      exact hxU
  have hj : Set.range (j ≫ i) ⊆ Set.range U'.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply, hB y]
    exact hxU
  let iU := IsOpenImmersion.lift U'.ι (j ≫ i) hj
  refine ⟨U', hU, fun _ hy ↦ (hUV hy).1, hxU, iU, ?_⟩
  apply IsPullback.flip
  refine IsOpenImmersion.isPullback iU j U'.ι i ?_ ?_
  · exact (IsOpenImmersion.lift_fac U'.ι (j ≫ i) hj).symm
  · simpa only [Scheme.Opens.opensRange_ι] using hRange

end Langlands.Henniart.Laumon
