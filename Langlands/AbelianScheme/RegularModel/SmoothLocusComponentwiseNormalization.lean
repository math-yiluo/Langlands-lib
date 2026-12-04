import Langlands.AbelianScheme.SmoothLocusNormalization
import WeilConjectures.AlgebraicGeometry.Morphisms.NormalizationDenseOpen
import WeilConjectures.AlgebraicGeometry.Reduced.ReducedAlgebraicNormalizationFieldChange
import WeilConjectures.AlgebraicGeometry.Regular

/-! # The normalization in the smooth locus and the componentwise normalization -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AbelianScheme

private theorem isIso_restrict_of_le
    {X Y : Scheme.{u}} (f : X ⟶ Y) {U W : Y.Opens} (h : U ≤ W)
    [IsIso (f ∣_ W)] : IsIso (f ∣_ U) := by
  let V := W.ι ⁻¹ᵁ U
  have hi : W.ι ''ᵁ V = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  have hs : IsIso (f ∣_ W ∣_ V) := (isPullback_morphismRestrict (f ∣_ W) V).isIso_fst_of_isIso
  rw [← hi]
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff (morphismRestrictRestrict f W V)).mp hs

private theorem exists_relativeNormalization_iso_normal_model
    {U X T : Scheme.{u}} (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j]
    (n : T ⟶ X) [IsIntegralHom n] [IsLocallyNoetherian T]
    (hnormal : ∀ t : T, IsDomain (T.presheaf.stalk t) ∧ IsIntegrallyClosed (T.presheaf.stalk t))
    (V : T.Opens) [QuasiCompact V.ι] (hV : Dense (V : Set T))
    (e : U ≅ V.toScheme) (he : e.hom ≫ V.ι ≫ n = j) :
    ∃ a : j.normalization ≅ T, a.hom ≫ n = j.fromNormalization := by
  let : IsIso V.ι.fromNormalization := Scheme.isIso_fromNormalization_denseOpen hnormal V hV
  let h := j.normalizationDesc (e.hom ≫ V.ι) n (by rw [Category.assoc]; exact he.symm)
  have hh : h ≫ n = j.fromNormalization := j.normalizationDesc_comp ..
  have hU : j.toNormalization ≫ h = e.hom ≫ V.ι := j.toNormalization_normalizationDesc ..
  have hVι : V.ι = (e.inv ≫ j.toNormalization) ≫ h := by
    rw [Category.assoc, hU, Iso.inv_hom_id_assoc]
  let t := V.ι.normalizationDesc (e.inv ≫ j.toNormalization) h hVι
  let s := inv V.ι.fromNormalization ≫ t
  have hsh : s ≫ h = 𝟙 T := by
    rw [show s = inv V.ι.fromNormalization ≫ t from rfl, Category.assoc,
      show t ≫ h = V.ι.fromNormalization from V.ι.normalizationDesc_comp .., IsIso.inv_hom_id]
  have hsj : s ≫ j.fromNormalization = n := by
    rw [← hh, ← Category.assoc, hsh, Category.id_comp]
  have hsplit : V.ι ≫ inv V.ι.fromNormalization = V.ι.toNormalization := by
    apply (cancel_mono V.ι.fromNormalization).mp
    simp
  have hVs : V.ι ≫ s = e.inv ≫ j.toNormalization := by
    rw [show s = inv V.ι.fromNormalization ≫ t from rfl, ← Category.assoc, hsplit]
    exact V.ι.toNormalization_normalizationDesc ..
  have hhs : h ≫ s = 𝟙 j.normalization := by
    apply Scheme.Hom.normalization.hom_ext j _ _ j.fromNormalization
    · rw [← Category.assoc, hU, Category.assoc, hVs, Iso.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, hsj, hh]
    · exact Category.id_comp _
  exact ⟨⟨h, s, hhs, hsh⟩, hh⟩

/-- Over a perfect field, the relative normalization of a reduced proper
scheme in its smooth locus is its componentwise normalization. -/
theorem exists_smoothLocusNormalization_iso_reducedNormalization
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [IsReduced X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [LocallyOfFinitePresentation p] [IsLocallyNoetherian X] :
    ∃ a : smoothLocusNormalization p ≅ X.reducedNormalization,
      a.hom ≫ X.fromReducedNormalization = fromSmoothLocusNormalization p := by
  let U := p.smoothLocus
  let j := U.ι
  let n := X.fromReducedNormalization
  let V := n ⁻¹ᵁ U
  let : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  obtain ⟨hf, -, ⟨W, hW, -, hWi⟩, -⟩ := reduced_algebraic_normalization_field_change X p
  let : IsFinite n := hf
  let : IsIso (n ∣_ W) := hWi
  let : IsNoetherian X.reducedNormalization := isNoetherian_of_locallyOfFiniteType (n ≫ p)
  let : Smooth (j ≫ p) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← j.preimage_smoothLocus_eq p, Scheme.Opens.ι_preimage_self]
  let : IsRegular U.toScheme := IsRegular.of_smooth (j ≫ p)
  have hUW : U ≤ W := by
    intro x hx
    let y : U.toScheme := ⟨x, hx⟩
    let e := (asIso (j.stalkMap y)).commRingCatIsoToRingEquiv
    let : IsIntegrallyClosed (U.toScheme.presheaf.stalk y) := IsRegular.isIntegrallyClosed_stalk y
    exact (hW x).mpr ⟨e.injective.isDomain e.toRingHom, IsIntegrallyClosed.of_equiv e.symm⟩
  let : IsIso (n ∣_ U) := isIso_restrict_of_le n hUW
  let d : U.toScheme ≅ V.toScheme := (asIso (n ∣_ U)).symm
  have hd : d.hom ≫ V.ι ≫ n = j := by
    rw [← morphismRestrict_ι n U]
    exact IsIso.inv_hom_id_assoc _ _
  have hV := dense_preimage_normalization X p U p.dense_smoothLocus_of_perfectField
  exact exists_relativeNormalization_iso_normal_model j n (normal_normalization X) V hV d hd

end Langlands.AbelianScheme
