import Langlands.AlgebraicGeometry.ResolutionGeometry
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.RelativeGluing

/-! # Gluing resolutions over the smooth locus

Compatible resolutions over a locally directed open cover give a resolution of the base
scheme. Each local model is required to be the pullback of every model to which it maps. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} {𝒰 : X.OpenCover} [Category 𝒰.I₀] [𝒰.LocallyDirected]

set_option backward.isDefEq.respectTransparency false in
/-- Glue local smooth-locus resolutions whose transition squares are cartesian. -/
noncomputable def SmoothLocusResolution.glue [Small.{u} 𝒰.I₀] [Quiver.IsThin 𝒰.I₀]
    (f : X ⟶ S) [LocallyOfFinitePresentation f] (d : Scheme.Cover.RelativeGluingData 𝒰)
    (hSmooth : ∀ i, Smooth (d.natTrans.app i ≫ (𝒰.f i ≫ f)))
    (hProper : ∀ i, IsProper (d.natTrans.app i))
    (hIso : ∀ i, IsIso (d.natTrans.app i ∣_ (𝒰.f i ≫ f).smoothLocus))
    (hDense : ∀ i, Dense ((d.natTrans.app i ⁻¹ᵁ (𝒰.f i ≫ f).smoothLocus :
      (d.functor.obj i).Opens) : Set (d.functor.obj i))) : SmoothLocusResolution f where
  source := d.glued
  hom := d.toBase
  smooth := by
    refine IsZariskiLocalAtSource.of_openCover (P := @_root_.AlgebraicGeometry.Smooth.{u})
      (f := d.toBase ≫ f) d.cover fun i ↦ ?_
    change Smooth ((colimit.ι d.functor i ≫ d.toBase) ≫ f)
    rw [d.ι_toBase, Category.assoc]
    exact hSmooth i
  proper := by
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsProper) 𝒰).mpr fun i ↦ ?_
    have h := (d.isPullback_natTrans_ι_toBase i).flip
    change IsProper (pullback.snd d.toBase (𝒰.f i))
    exact (MorphismProperty.arrow_mk_iso_iff (P := @IsProper)
      (Arrow.isoMk' _ _ h.isoPullback (Iso.refl _)
        (by simpa only [Iso.refl_hom, Category.comp_id] using h.isoPullback_hom_snd))).mp
      (hProper i)
  isIso_restrict := by
    let U := f.smoothLocus
    refine (IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
      (𝒰.restrict U)).mpr fun i ↦ ?_
    change 𝒰.I₀ at i
    let p : d.functor.obj i ⟶ 𝒰.X i := d.natTrans.app i
    let j := 𝒰.f i
    have hi : IsIso (p ∣_ j ⁻¹ᵁ U) := by
      change IsIso (p ∣_ (𝒰.f i) ⁻¹ᵁ f.smoothLocus)
      rw [(𝒰.f i).preimage_smoothLocus_eq f]
      exact hIso i
    have hOuter := (isPullback_morphismRestrict p (j ⁻¹ᵁ U)).paste_vert
      (d.isPullback_natTrans_ι_toBase i)
    have hOuter' : IsPullback (p ∣_ j ⁻¹ᵁ U)
        ((p ⁻¹ᵁ j ⁻¹ᵁ U).ι ≫ colimit.ι d.functor i) ((j ∣_ U) ≫ U.ι) d.toBase := by
      rw [morphismRestrict_ι]
      exact hOuter
    have h := (hOuter'.of_bot' (isPullback_morphismRestrict d.toBase U)).flip
    change IsIso (pullback.snd (d.toBase ∣_ U) (j ∣_ U))
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (Arrow.isoMk' _ _ h.isoPullback (Iso.refl _)
        (by simpa only [Iso.refl_hom, Category.comp_id] using h.isoPullback_hom_snd))).mp hi
  dense_preimage := by
    intro y
    obtain ⟨i, x, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective d.functor y
    let j := colimit.ι d.functor i
    have h : Dense ((j ⁻¹ᵁ d.toBase ⁻¹ᵁ f.smoothLocus : (d.functor.obj i).Opens) :
        Set (d.functor.obj i)) := by
      dsimp only [j]
      rw [← Scheme.Hom.comp_preimage, d.ι_toBase]
      let p : d.functor.obj i ⟶ 𝒰.X i := d.natTrans.app i
      change Dense (((p ≫ 𝒰.f i) ⁻¹ᵁ f.smoothLocus : (d.functor.obj i).Opens) :
        Set (d.functor.obj i))
      rw [Scheme.Hom.comp_preimage, (𝒰.f i).preimage_smoothLocus_eq f]
      exact hDense i
    exact closure_mono (Set.image_preimage_subset _ _) (mem_closure_image j.continuous.continuousAt (h x))

end Langlands.AlgebraicGeometry
