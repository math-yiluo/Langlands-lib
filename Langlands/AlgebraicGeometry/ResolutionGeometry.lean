import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Resolution over the smooth locus

A morphism that is an isomorphism over the smooth locus with dense inverse image
has the restriction and density properties of resolution over each smooth open. -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

variable {X Y S : Scheme.{u}}

/-- A smooth scheme mapping properly to `X`, isomorphically over the smooth
locus of `X ⟶ S`, with dense inverse image of that locus. -/
structure SmoothLocusResolution (f : X ⟶ S) [LocallyOfFinitePresentation f] where
  source : Scheme.{u}
  hom : source ⟶ X
  smooth : Smooth (hom ≫ f)
  proper : IsProper hom
  isIso_restrict : IsIso (hom ∣_ f.smoothLocus)
  dense_preimage : Dense ((hom ⁻¹ᵁ f.smoothLocus : source.Opens) : Set source)

/-- An isomorphism over an open with dense inverse image remains an isomorphism
on smaller opens. The inverse image of a smaller dense open is also dense. -/
theorem isIso_restrict_and_dense_preimage (π : Y ⟶ X) {U V : X.Opens} (hUV : U ≤ V)
    [IsIso (π ∣_ V)] (hV : Dense ((π ⁻¹ᵁ V : Y.Opens) : Set Y)) :
    IsIso (π ∣_ U) ∧ (Dense (U : Set X) → Dense ((π ⁻¹ᵁ U : Y.Opens) : Set Y)) := by
  let W := V.ι ⁻¹ᵁ U
  have hImage : V.ι ''ᵁ W = U := by
    change V.ι ''ᵁ (V.ι ⁻¹ᵁ U) = U
    rw [V.ι.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hUV]
  refine ⟨?_, fun hU ↦ ?_⟩
  · exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictRestrict π V W ≪≫ morphismRestrictEq π hImage)).mp inferInstance
  · have hW : Dense (W : Set V.toScheme) := hU.preimage V.ι.isOpenEmbedding.isOpenMap
    have hPreimage : Dense (((π ∣_ V) ⁻¹ᵁ W : (π ⁻¹ᵁ V).toScheme.Opens) :
        Set (π ⁻¹ᵁ V).toScheme) :=
      hW.preimage (π ∣_ V).homeomorph.isOpenMap
    have hRange : DenseRange (π ⁻¹ᵁ V).ι := by
      simpa only [DenseRange, Scheme.Opens.range_ι] using hV
    rw [← hImage, ← image_morphismRestrict_preimage]
    exact hRange.dense_image (π ⁻¹ᵁ V).ι.continuous hPreimage

/-- Restriction and density over the smooth locus imply the clauses over every smooth open. -/
theorem resolutionClauses_of_smoothLocus (f : X ⟶ S) [LocallyOfFinitePresentation f]
    (π : Y ⟶ X) [IsIso (π ∣_ f.smoothLocus)]
    (hDense : Dense ((π ⁻¹ᵁ f.smoothLocus : Y.Opens) : Set Y))
    (U : X.Opens) [Smooth (U.ι ≫ f)] :
    IsIso (π ∣_ U) ∧ (Dense (U : Set X) → Dense ((π ⁻¹ᵁ U : Y.Opens) : Set Y)) := by
  have hPreimage : U.ι ⁻¹ᵁ f.smoothLocus = ⊤ :=
    (U.ι.preimage_smoothLocus_eq f).trans (U.ι ≫ f).smoothLocus_eq_top
  have hU : U ≤ f.smoothLocus := by
    intro x hx
    have hxTop : (⟨x, hx⟩ : U.toScheme) ∈ (⊤ : U.toScheme.Opens) := trivial
    rw [← hPreimage] at hxTop
    exact hxTop
  exact isIso_restrict_and_dense_preimage π hU hDense

/-- A resolution over the smooth locus has the required properties over each smooth open. -/
theorem SmoothLocusResolution.resolutionClauses {f : X ⟶ S} [LocallyOfFinitePresentation f]
    (R : SmoothLocusResolution f) (U : X.Opens) [Smooth (U.ι ≫ f)] :
    IsIso (R.hom ∣_ U) ∧ (Dense (U : Set X) → Dense ((R.hom ⁻¹ᵁ U : R.source.Opens) :
      Set R.source)) := by
  have := R.isIso_restrict
  exact resolutionClauses_of_smoothLocus f R.hom R.dense_preimage U

end Langlands.AlgebraicGeometry
