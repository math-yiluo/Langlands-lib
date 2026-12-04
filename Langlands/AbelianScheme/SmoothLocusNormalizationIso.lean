import Langlands.AbelianScheme.SmoothLocusNormalization
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar

/-! # Transport of normalization in the smooth locus across isomorphisms -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

namespace Langlands.AbelianScheme

private theorem exists_normalizationIso_of_iso_square {A B X Y : Scheme.{u}}
    (f : A ⟶ X) (g : B ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact g] [QuasiSeparated g] (a : A ≅ B) (e : X ≅ Y)
    (h : f ≫ e.hom = a.hom ≫ g) :
    ∃ n : f.normalization ≅ g.normalization,
      n.hom ≫ g.fromNormalization = f.fromNormalization ≫ e.hom := by
  have h₁ : f = (a.hom ≫ g.toNormalization) ≫ g.fromNormalization ≫ e.inv := by
    apply (cancel_mono e.hom).mp
    simpa [Category.assoc] using h
  have h₂ : g = (a.inv ≫ f.toNormalization) ≫ f.fromNormalization ≫ e.hom := by
    apply (cancel_epi a.hom).mp
    simpa [Category.assoc] using h.symm
  let n₁ := f.normalizationDesc (a.hom ≫ g.toNormalization) (g.fromNormalization ≫ e.inv) h₁
  let n₂ := g.normalizationDesc (a.inv ≫ f.toNormalization) (f.fromNormalization ≫ e.hom) h₂
  have hfa : f.toNormalization ≫ n₁ = a.hom ≫ g.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc ..
  have hgb : g.toNormalization ≫ n₂ = a.inv ≫ f.toNormalization :=
    Scheme.Hom.toNormalization_normalizationDesc ..
  have hbg : n₂ ≫ f.fromNormalization ≫ e.hom = g.fromNormalization :=
    Scheme.Hom.normalizationDesc_comp ..
  have hag : n₁ ≫ g.fromNormalization = f.fromNormalization ≫ e.hom := by
    have H : n₁ ≫ g.fromNormalization ≫ e.inv = f.fromNormalization :=
      Scheme.Hom.normalizationDesc_comp ..
    simpa [Category.assoc] using congrArg (· ≫ e.hom) H
  have hbf : n₂ ≫ f.fromNormalization = g.fromNormalization ≫ e.inv := by
    simpa [Category.assoc] using congrArg (· ≫ e.inv) hbg
  have h₁₂ : n₁ ≫ n₂ = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization
    · rw [← Category.assoc, hfa, Category.assoc, hgb, Iso.hom_inv_id_assoc, Category.comp_id]
    · rw [Category.assoc, hbf, ← Category.assoc, hag, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · simp
  have h₂₁ : n₂ ≫ n₁ = 𝟙 _ := by
    apply Scheme.Hom.normalization.hom_ext _ _ _ g.fromNormalization
    · rw [← Category.assoc, hgb, Category.assoc, hfa, Iso.inv_hom_id_assoc, Category.comp_id]
    · rw [Category.assoc, hag, hbg]
    · simp
  exact ⟨⟨n₁, n₂, h₁₂, h₂₁⟩, hag⟩

set_option backward.isDefEq.respectTransparency false in
private theorem smoothLocus_comp_iso {X S T : Scheme.{u}} (p : X ⟶ S)
    [LocallyOfFinitePresentation p] (d : S ≅ T) : (p ≫ d.hom).smoothLocus = p.smoothLocus := by
  ext x
  change x ∈ (p ≫ d.hom).smoothLocus ↔ x ∈ p.smoothLocus
  rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.mem_smoothLocus]
  have hd := RingHom.FormallySmooth.respectsIso.cancel_left_isIso
    (d.hom.stalkMap (p x)) (p.stalkMap x)
  rwa [← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp] at hd

/-- Isomorphic morphisms of locally Noetherian schemes have isomorphic relative
normalizations in their smooth loci, compatibly with the maps to their sources. -/
theorem exists_smoothLocusNormalizationIso_of_iso_square {X Y S T : Scheme.{u}}
    [NoetherianSpace X] [NoetherianSpace Y] (p : X ⟶ S) (q : Y ⟶ T)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation q]
    (e : X ≅ Y) (d : S ≅ T) (h : p ≫ d.hom = e.hom ≫ q) :
    letI : NoetherianSpace p.smoothLocus.toScheme := p.smoothLocus.ι.isOpenEmbedding.isInducing.noetherianSpace
    letI : NoetherianSpace q.smoothLocus.toScheme := q.smoothLocus.ι.isOpenEmbedding.isInducing.noetherianSpace
    ∃ n : p.smoothLocus.ι.normalization ≅ q.smoothLocus.ι.normalization,
      n.hom ≫ q.smoothLocus.ι.fromNormalization =
        p.smoothLocus.ι.fromNormalization ≫ e.hom := by
  letI : NoetherianSpace p.smoothLocus.toScheme := p.smoothLocus.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : NoetherianSpace q.smoothLocus.toScheme := q.smoothLocus.ι.isOpenEmbedding.isInducing.noetherianSpace
  have he : e.hom ⁻¹ᵁ q.smoothLocus = p.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, ← smoothLocus_comp_iso p d]
    ext x
    change x ∈ (e.hom ≫ q).smoothLocus ↔ x ∈ (p ≫ d.hom).smoothLocus
    simp only [Scheme.Hom.mem_smoothLocus, h]
  let a := X.isoOfEq he.symm ≪≫ asIso (e.hom ∣_ q.smoothLocus)
  have ha : p.smoothLocus.ι ≫ e.hom = a.hom ≫ q.smoothLocus.ι := by
    simp [a]
  exact exists_normalizationIso_of_iso_square p.smoothLocus.ι q.smoothLocus.ι a e ha

/-- Arithmetic genus is preserved by an isomorphism over the field. -/
theorem arithmeticGenus_eq_of_iso_over_field {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (e : X ≅ Y)
    [e.hom.IsOver (Spec (.of k))] : Scheme.arithmeticGenus k X = Scheme.arithmeticGenus k Y := by
  have := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  exact (Scheme.Modules.finrankH_congr k (Scheme.Modules.pullbackObjUnitIso e.hom).symm 1).trans
    (Scheme.Modules.finrankH_pullback_of_isIso e.hom (SheafOfModules.unit Y.ringCatSheaf) 1)

/-- For any pullback square realizing extension of the ground field, the arithmetic genus
agrees with that over the original field. -/
theorem arithmeticGenus_eq_of_field_isPullback {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [QuasiCompact p] [QuasiSeparated p]
    (q : Y ⟶ Spec (.of K)) (g : Y ⟶ X) (h : IsPullback g q p (Spec.algebraMap k K)) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : Y.Over (Spec (.of K)) := ⟨q⟩
    Scheme.arithmeticGenus K Y = Scheme.arithmeticGenus k X := by
  letI pOver : X.Over (Spec (.of k)) := ⟨p⟩
  letI qOver : Y.Over (Spec (.of K)) := ⟨q⟩
  letI pbOver : (pullback p (Spec.algebraMap k K)).Over (Spec (.of K)) :=
    ⟨pullback.snd p (Spec.algebraMap k K)⟩
  haveI : QuasiCompact (X ↘ Spec (.of k)) := ‹QuasiCompact p›
  haveI : QuasiSeparated (X ↘ Spec (.of k)) := ‹QuasiSeparated p›
  let e := h.isoPullback
  have he : @Scheme.Hom.IsOver Y (pullback p (Spec.algebraMap k K)) e.hom
    (Spec (.of K)) qOver pbOver := ⟨h.isoPullback_hom_snd⟩
  exact (@arithmeticGenus_eq_of_iso_over_field K _ Y (pullback p (Spec.algebraMap k K))
    qOver pbOver e he).trans
    (Scheme.arithmeticGenus_pullback (k := k) (X := X) K)

end Langlands.AbelianScheme
