import Langlands.AlgebraicGeometry.NormalCrossingsComplement
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalIso

/-! # Descent of the local conclusions of principalization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MorphismProperty

namespace Langlands.AlgebraicGeometry

private abbrev IsSncOpen {R : Scheme} (f : R ⟶ Spec (.of ℂ)) (V : R.Opens) : Prop :=
  IsStrictNormalCrossingsComplement
    (Over.homMk V.ι rfl : Over.mk (V.ι ≫ f) ⟶ Over.mk f)

private theorem isSncOpen_of_surjective_isLocalIso {R R' : Scheme}
    (f : R ⟶ Spec (.of ℂ)) (q : R' ⟶ R) [IsLocalIso q] [Surjective q] (V : R.Opens)
    (h : IsSncOpen (q ≫ f) (q ⁻¹ᵁ V)) : IsSncOpen f V := by
  obtain ⟨_, h⟩ := h
  refine ⟨inferInstanceAs (IsOpenImmersion V.ι), fun r ↦ ?_⟩
  obtain ⟨r', rfl⟩ := q.surjective r
  obtain ⟨O, hr'O, hO⟩ := IsLocalIso.exists_isOpenImmersion (f := q) r'
  obtain ⟨W, hr'W, n, v, s, het, hV⟩ := h r'
  change R'.Opens at W
  let a := (W ⊓ O).ι ≫ q
  have : IsOpenImmersion a := by
    change IsOpenImmersion ((W ⊓ O).ι ≫ q)
    rw [← R'.homOfLE_ι (U := W ⊓ O) (V := O) inf_le_right, Category.assoc]
    infer_instance
  let b := a.isoOpensRange.inv ≫ R'.homOfLE (U := W ⊓ O) (V := W) inf_le_left
  have hb : b ≫ W.ι ≫ q = a.opensRange.ι := by
    unfold b
    rw [Category.assoc, Scheme.homOfLE_ι_assoc]
    exact a.isoOpensRange_inv_comp
  have hr' : r' ∈ W ⊓ O := ⟨hr'W, hr'O⟩
  refine ⟨a.opensRange, ⟨⟨r', hr'⟩, rfl⟩, n, b.appTop ∘ v, s, ?_, ?_⟩
  · change Etale (AffineSpace.homOfVector (a.opensRange.ι ≫ f) (b.appTop ∘ v))
    have hbf : b ≫ (W.ι ≫ q ≫ f) = a.opensRange.ι ≫ f := by
      simpa only [Category.assoc] using congrArg (· ≫ f) hb
    rw [← hbf, ← AffineSpace.comp_homOfVector v b]
    change Etale (AffineSpace.homOfVector (W.ι ≫ q ≫ f) v) at het
    have : IsOpenImmersion b := inferInstanceAs (IsOpenImmersion
      (a.isoOpensRange.inv ≫ R'.homOfLE (U := W ⊓ O) (V := W) inf_le_left))
    infer_instance
  · change W.ι ⁻¹ᵁ (q ⁻¹ᵁ V).ι.opensRange = _ at hV
    simp only [Scheme.Opens.opensRange_ι] at hV
    change a.opensRange.ι ⁻¹ᵁ V.ι.opensRange = _
    rw [Scheme.Opens.opensRange_ι, ← hb, Scheme.Hom.comp_preimage b (W.ι ≫ q),
      Scheme.Hom.comp_preimage W.ι q, hV, Scheme.preimage_basicOpen_top, map_prod]
    rfl

universe u

private theorem smooth_of_surjective_isLocalIso {R R' Y : Scheme.{u}} (f : R ⟶ Y)
    (q : R' ⟶ R) [IsLocalIso q] [Surjective q] [Smooth (q ≫ f)] : Smooth f := by
  classical
  choose U hU hq using IsLocalIso.exists_isOpenImmersion (f := q)
  let W (r' : R') := ((U r').ι ≫ q).opensRange
  have hcov : (⨆ r', W r') = ⊤ := by
    apply top_le_iff.mp
    intro r _
    obtain ⟨r', rfl⟩ := q.surjective r
    exact Opens.mem_iSup.mpr ⟨r', ⟨⟨r', hU r'⟩, rfl⟩⟩
  have : IsZariskiLocalAtSource @Smooth.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth.{u}) W hcov
  intro r'
  change Smooth (((U r').ι ≫ q).opensRange.ι ≫ f)
  rw [← ((U r').ι ≫ q).isoOpensRange_inv_comp, Category.assoc, Category.assoc]
  infer_instance

private theorem isIso_morphismRestrict_of_isPullback {R R' Y Y' : Scheme}
    {q : R' ⟶ R} {π' : R' ⟶ Y'} {π : R ⟶ Y} {g : Y' ⟶ Y}
    [Surjective g] [Flat g] [QuasiCompact g] (sq : IsPullback q π' π g)
    (V : Y.Opens) (h : IsIso (π' ∣_ (g ⁻¹ᵁ V))) : IsIso (π ∣_ V) := by
  let V' := g ⁻¹ᵁ V
  let W := π ⁻¹ᵁ V
  let W' := π' ⁻¹ᵁ V'
  have h₀ : ((π' ∣_ V') ≫ (g ∣_ V)) ≫ V.ι = (W'.ι ≫ q) ≫ π := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, morphismRestrict_ι,
      Category.assoc, Category.assoc, sq.w]
  let qV : W'.toScheme ⟶ W.toScheme :=
    (isPullback_morphismRestrict π V).lift ((π' ∣_ V') ≫ (g ∣_ V)) (W'.ι ≫ q) h₀
  have hqV₁ : qV ≫ (π ∣_ V) = (π' ∣_ V') ≫ (g ∣_ V) :=
    (isPullback_morphismRestrict π V).lift_fst _ _ _
  have hqV₂ : qV ≫ W.ι = W'.ι ≫ q := (isPullback_morphismRestrict π V).lift_snd _ _ _
  have ht := (isPullback_morphismRestrict π' V').paste_vert sq.flip
  rw [← hqV₂, ← morphismRestrict_ι] at ht
  have hsqV := ht.of_bot hqV₁.symm (isPullback_morphismRestrict π V)
  have : Surjective (g ∣_ V) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict g V).flip inferInstance
  exact of_isPullback_of_descendsAlong (P := isomorphisms Scheme)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hsqV
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ h

/-- In a cartesian square with a quasi-compact surjective local isomorphism as base
change, smoothness of the source, the isomorphism over the open, and the strict normal
crossings complement descend. -/
abbrev PrincipalizationOpenDescentStatement : Prop :=
  ∀ {Y Y' R R' : Scheme} (f : Y ⟶ Spec (.of ℂ)) {g : Y' ⟶ Y}
    {π : R ⟶ Y} {π' : R' ⟶ Y'} {q : R' ⟶ R}
    [IsLocalIso g] [Surjective g] [QuasiCompact g]
    (_ : IsPullback q π' π g) (V : Y.Opens),
    Smooth (π' ≫ g ≫ f) → IsIso (π' ∣_ (g ⁻¹ᵁ V)) →
    IsStrictNormalCrossingsComplement
      (Over.homMk (π' ⁻¹ᵁ (g ⁻¹ᵁ V)).ι rfl :
        Over.mk ((π' ⁻¹ᵁ (g ⁻¹ᵁ V)).ι ≫ π' ≫ g ≫ f) ⟶ Over.mk (π' ≫ g ≫ f)) →
    Smooth (π ≫ f) ∧ IsIso (π ∣_ V) ∧
      IsStrictNormalCrossingsComplement
        (Over.homMk (π ⁻¹ᵁ V).ι rfl :
          Over.mk ((π ⁻¹ᵁ V).ι ≫ π ≫ f) ⟶ Over.mk (π ≫ f))

theorem principalization_openDescent : PrincipalizationOpenDescentStatement := by
  intro Y Y' R R' f g π π' q _ _ _ sq V hSmooth hIso hSnc
  have : IsLocalIso q := MorphismProperty.of_isPullback sq.flip inferInstance
  have : Surjective q := MorphismProperty.of_isPullback sq.flip inferInstance
  have : ContainsIdentities (@Flat : MorphismProperty Scheme.{0}) := ⟨fun _ ↦ inferInstance⟩
  have : IsZariskiLocalAtSource (@Flat : MorphismProperty Scheme.{0}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  have hflat : (@IsLocalIso : MorphismProperty Scheme.{0}) ≤ @Flat :=
    IsLocalIso.le_of_isZariskiLocalAtSource _
  have : Flat g := hflat Y' Y g inferInstance
  have hw : q ≫ π ≫ f = π' ≫ g ≫ f := sq.w_assoc f
  have hv : q ⁻¹ᵁ (π ⁻¹ᵁ V) = π' ⁻¹ᵁ (g ⁻¹ᵁ V) := by
    simp only [← Scheme.Hom.comp_preimage, sq.w]
  change IsSncOpen (π' ≫ g ≫ f) (π' ⁻¹ᵁ (g ⁻¹ᵁ V)) at hSnc
  rw [← hw] at hSmooth hSnc
  rw [← hv] at hSnc
  refine ⟨smooth_of_surjective_isLocalIso (π ≫ f) q,
    isIso_morphismRestrict_of_isPullback sq V hIso, ?_⟩
  exact isSncOpen_of_surjective_isLocalIso (π ≫ f) q _ hSnc

end Langlands.AlgebraicGeometry
