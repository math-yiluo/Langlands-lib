import Langlands.AlgebraicGeometry.PrincipalizationChart
import Langlands.AlgebraicGeometry.PrincipalizationDimensionReduction
import Langlands.AlgebraicGeometry.PrincipalizationOpenDescent
import Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses
import Hironaka.Scheme.BlowUpSequence.AffineCover

/-! # Proof of principalization in the form of supports from the Hironaka copy

This file is the bridge between the Library and the copy of the Lean formalization of
Hironaka's theorems kept under `Hironaka/`. It proves `PrincipalizationStatement`: for a smooth
quasi-compact scheme `Y` over `ℂ` and a dense open `V`, there is a smooth `R` over `ℂ` with a
proper `π : R ⟶ Y` that is an isomorphism over `V` and such that `π ⁻¹ V` is the complement of
a strict normal crossings divisor in the sense of `IsStrictNormalCrossingsComplement`.

The copy's theorem `AlgebraicGeometry.exists_functorial_principalization` is Kollár's
Theorem 35 (functorial principalization), stated for triples over a field of characteristic
zero whose ambient scheme is separated, of finite type and smooth of one relative dimension.
The proof reduces to constant relative dimension (`principalization_of_constantRelativeDimension`),
applies the copy's theorem with empty boundary on the finite disjoint affine cover of `Y`,
descends the resulting blow-up sequence along the cover with the copy's
`Scheme.BlowUpSequence.exists_pullback_eq_of_kernelPair` (as in the proof of Kollár's
Proposition 37), and transfers the conclusions to `Y` with `principalization_openDescent`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Langlands.AlgebraicGeometry

/-- The complement of the support of the inverse image of the vanishing ideal of `V.compl` is
the preimage of `V`. -/
private theorem complement_support_comap_vanishingIdeal {X Y : Scheme}
    (p : X ⟶ Y) (V : Y.Opens) :
    ((Scheme.IdealSheafData.vanishingIdeal V.compl).comap p).support.compl = p ⁻¹ᵁ V := by
  apply SetLike.coe_injective
  change (((Scheme.IdealSheafData.vanishingIdeal V.compl).comap p).support : Set X)ᶜ =
    p ⁻¹' (V : Set Y)
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage,
    Scheme.IdealSheafData.coe_support_vanishingIdeal]
  change (p ⁻¹' (V : Set Y)ᶜ)ᶜ = p ⁻¹' (V : Set Y)
  rw [← Set.preimage_compl, compl_compl]

/-- On a locally Noetherian scheme, an ideal sheaf whose support has dense complement has a
nonzero stalk at every point. If the stalk at `x` were zero, the finitely many generators of the
ideal over an affine neighbourhood of `x` would have zero germs at `x`, hence vanish on an open
neighbourhood `W` of `x`; every stalk of the ideal at a point of `W` would then be zero, while it
is the unit ideal at a point of `W` outside the support, which exists by density. -/
private theorem isNonzeroEverywhere_of_dense_compl_support {X : Scheme}
    [IsLocallyNoetherian X] (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    I.IsNonzeroEverywhere := by
  intro x hx
  obtain ⟨U, hxU⟩ := Scheme.IdealSheafData.exists_affineOpens_mem x
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (I.ideal U)
  have hgen : ∀ g ∈ s, ∀ᶠ y in nhds x, ∀ hy : y ∈ U.1,
      (X.presheaf.germ U.1 y hy).hom g = 0 := by
    intro g hg
    have hgx : (X.presheaf.germ U.1 x hxU).hom g = 0 := by
      have hmem : (X.presheaf.germ U.1 x hxU).hom g ∈ I.stalkIdeal x := by
        rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ I U hxU]
        exact Ideal.mem_map_of_mem _ (hs ▸ Ideal.subset_span hg)
      rw [hx] at hmem
      exact (Submodule.mem_bot _).mp hmem
    obtain ⟨W, hxW, iU, iU', hW⟩ := TopCat.Presheaf.germ_eq X.presheaf x hxU hxU g 0
      (by rw [map_zero]; exact hgx)
    rw [map_zero] at hW
    filter_upwards [W.2.mem_nhds hxW] with y hyW hyU
    rw [← X.presheaf.germ_res_apply iU y hyW g, hW, map_zero]
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp
    (((Filter.eventually_all_finset s).mpr hgen).and (U.1.2.mem_nhds hxU))
  obtain ⟨y, hyt, hyI⟩ := hI.inter_open_nonempty t ht ⟨x, hxt⟩
  obtain ⟨hy, hyU⟩ := hts hyt
  have hbot : I.stalkIdeal y = ⊥ := by
    rw [Scheme.IdealSheafData.stalkIdeal_eq_map_germ I U hyU, ← hs, Ideal.map_span]
    refine Ideal.span_eq_bot.mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact hy g hg hyU
  have htop := Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support I hyI
  exact bot_ne_top (hbot.symm.trans htop)

/-- The same along a composite of two inverse images. -/
private theorem complement_support_comap_comap_vanishingIdeal {X Y Z : Scheme}
    (p : X ⟶ Y) (q : Y ⟶ Z) (V : Z.Opens) :
    (((Scheme.IdealSheafData.vanishingIdeal V.compl).comap q).comap p).support.compl =
      p ⁻¹ᵁ (q ⁻¹ᵁ V) := by
  rw [← Scheme.IdealSheafData.comap_comp, complement_support_comap_vanishingIdeal,
    Scheme.Hom.comp_preimage]

/-- The triple of the copy, over `ℂ`, given by a separated smooth scheme of finite type of one
relative dimension, an ideal sheaf whose support has dense complement, and the empty divisor
family as boundary. -/
private def emptyBoundaryTriple {X : Scheme} (f : X ⟶ Spec (.of ℂ)) (n : ℕ)
    [FiniteType f] [IsSeparated f] [SmoothOfRelativeDimension n f]
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) : Triple ℂ where
  X := MorphismProperty.Over.mk ⊤ f ⟨inferInstance, inferInstance⟩
  smoothOfRelativeDimension := ⟨n, inferInstanceAs (SmoothOfRelativeDimension n f)⟩
  I := I
  isNonzeroEverywhere := by
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    exact isNonzeroEverywhere_of_dense_compl_support I hI
  E := Scheme.DivisorFamily.empty X
  isSnc := by
    have : Smooth f := SmoothOfRelativeDimension.smooth n f
    exact isSnc_empty_of_smooth (X := X) f

/-- If an ideal sheaf on a smooth complex scheme is the ideal of a simple normal crossing
divisor in the copy's sense (`IsIdealOfSncDivisor`), the complement of its support is a strict
normal crossings complement: at each closed point the copy's `exists_etaleCoordinatesAdapted_of_snc`
gives étale coordinates in which each component through the point is cut out by one coordinate,
and `preimage_complement_support_eq_basicOpen` identifies the complement in the chart. -/
private theorem isStrictNormalCrossingsComplement_of_sncIdeal {X : Scheme}
    (f : X ⟶ Spec (.of ℂ)) (n : ℕ) [SmoothOfRelativeDimension n f]
    (I : X.IdealSheafData) (hI : I.IsIdealOfSncDivisor) (U : X.Opens)
    (hU : I.support.compl = U) :
    IsStrictNormalCrossingsComplement
      (Over.homMk U.ι rfl : Over.mk (U.ι ≫ f) ⟶ Over.mk f) := by
  classical
  subst hU
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨F, a, hF, rfl⟩ := hI
  refine @IsStrictNormalCrossingsComplement.of_closedPoints _ _ _
    (by change IsOpenImmersion (Scheme.Opens.ι _); infer_instance)
    (LocallyOfFiniteType.jacobsonSpace f) ?_
  intro x hx
  obtain ⟨m, z, hz, c, hc, hcomp⟩ := hF.2 x
  have hdim : m = n := by
    have h := hz.2
    rw [Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed f n hx] at h
    exact_mod_cast h
  subst m
  obtain ⟨E, c', -, -, hideal, hunit⟩ :=
    exists_etaleCoordinatesAdapted_of_snc f n F.component hx hz.1.symm
      (Z := ⊥) ∅ (by simp [Scheme.IdealSheafData.stalkIdeal_bot]) c hc hcomp
  obtain ⟨s, hs⟩ :=
    preimage_complement_support_eq_basicOpen F.component a x E.U E.v c' hideal hunit
  refine ⟨E.U.1, E.mem, n, E.U.1.topIso.inv ∘ E.v, s, ?_, ?_⟩
  · change Etale (AffineSpace.homOfVector (E.U.1.ι ≫ f) (E.U.1.topIso.inv ∘ E.v))
    have h : Etale (AffineSpace.homOfVector (E.U.1.ι ≫ f) (E.U.1.topIso.inv ∘ E.v) ≫
        (AffineSpace.SpecIso (Fin n) (.of ℂ)).hom) := by
      rw [homOfVector_comp_specIso]
      exact E.etale
    have h' : Etale ((AffineSpace.homOfVector (E.U.1.ι ≫ f) (E.U.1.topIso.inv ∘ E.v) ≫
        (AffineSpace.SpecIso (Fin n) (.of ℂ)).hom) ≫ (AffineSpace.SpecIso (Fin n) (.of ℂ)).inv) :=
      inferInstance
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'
  · simp only [Over.homMk_left, Scheme.Opens.opensRange_ι]
    exact hs

/-- Principalization in the form of supports for targets smooth of one relative dimension. -/
private theorem principalization_constantRelativeDimension :
    PrincipalizationConstantRelativeDimensionStatement := by
  classical
  intro n Y _ _ V hV
  have : Smooth Y.hom := SmoothOfRelativeDimension.smooth n Y.hom
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have : IsNoetherian Y.left := ⟨⟩
  let g := affineCoverDesc Y.left
  let τ₁ := affineCoverFst Y.left
  let τ₂ := affineCoverSnd Y.left
  have sq : IsPullback τ₁ τ₂ g g := isPullback_affineCoverFst_affineCoverSnd Y.left
  have hg := openImmersionCoprods_affineCoverDesc Y.left
  have hgs := surjective_affineCoverDesc Y.left
  have : Surjective g := ⟨hgs⟩
  have : IsLocalIso g := by
    refine IsZariskiLocalAtSource.of_openCover (P := @IsLocalIso)
      (sigmaOpenCover (fun i ↦ (finiteAffineCover Y.left).X i))
      fun (i : (finiteAffineCover Y.left).I₀) ↦ ?_
    change IsLocalIso (Sigma.ι (fun i ↦ (finiteAffineCover Y.left).X i) i ≫
      affineCoverDesc Y.left)
    rw [ι_comp_affineCoverDesc]
    exact ⟨fun _ ↦ ⟨⊤, trivial, inferInstance⟩⟩
  have : Smooth g := smooth_affineCoverDesc Y.left
  have : Smooth τ₁ := smooth_affineCoverFst Y.left
  have : Smooth τ₂ := smooth_affineCoverSnd Y.left
  have : SmoothOfRelativeDimension 0 g := smoothOfRelativeDimension_zero_affineCoverDesc Y.left
  have : SmoothOfRelativeDimension 0 τ₁ := smoothOfRelativeDimension_zero_affineCoverFst Y.left
  let f' := g ≫ Y.hom
  let f'' := τ₁ ≫ f'
  have : SmoothOfRelativeDimension n f' := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (g ≫ Y.hom))
  have : SmoothOfRelativeDimension n f'' := by
    simpa only [Nat.zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + n) (τ₁ ≫ f'))
  have : Smooth f' := inferInstanceAs (Smooth (g ≫ Y.hom))
  have : Smooth f'' := inferInstanceAs (Smooth (τ₁ ≫ f'))
  have : IsLocallyNoetherian (affineCoverScheme Y.left) :=
    LocallyOfFiniteType.isLocallyNoetherian f'
  have : IsNoetherian (affineCoverScheme Y.left) := ⟨⟩
  have : QuasiCompact g := quasiCompact_of_noetherianSpace_source g
  have : QuasiCompact τ₁ := MorphismProperty.of_isPullback sq.flip (inferInstance : QuasiCompact g)
  have : QuasiCompact f' := inferInstanceAs (QuasiCompact (g ≫ Y.hom))
  have : QuasiCompact f'' := inferInstanceAs (QuasiCompact (τ₁ ≫ f'))
  have : IsSeparated g := Hironaka.Sequence.openImmersionCoprods_isSeparated hg
  have : IsSeparated τ₁ := MorphismProperty.of_isPullback sq.flip (inferInstance : IsSeparated g)
  have : IsSeparated f' := IsSeparated.of_isAffineHom f'
  have : IsSeparated f'' := inferInstanceAs (IsSeparated (τ₁ ≫ f'))
  let I := Scheme.IdealSheafData.vanishingIdeal V.compl
  let T' := emptyBoundaryTriple f' n (I.comap g) (by
    rw [complement_support_comap_vanishingIdeal g V]
    exact hV.preimage g.isOpenMap)
  let T'' := emptyBoundaryTriple f'' n ((I.comap g).comap τ₁) (by
    rw [← Scheme.IdealSheafData.comap_comp, complement_support_comap_vanishingIdeal (τ₁ ≫ g) V]
    exact hV.preimage (τ₁ ≫ g).isOpenMap)
  let t₁ : T'' ⟶ T' :=
    ⟨MorphismProperty.Over.homMk τ₁ rfl, rfl, (empty_comap τ₁).symm⟩
  let t₂ : T'' ⟶ T' :=
    ⟨MorphismProperty.Over.homMk τ₂ (sq.w_assoc Y.hom).symm, by
      change (I.comap g).comap τ₁ = (I.comap g).comap τ₂
      simp only [← Scheme.IdealSheafData.comap_comp, sq.w],
      (empty_comap τ₂).symm⟩
  obtain ⟨BP, hBP, hfun, -, -⟩ := exists_functorial_principalization
  let S' := BP ℂ T'
  have hagree : S'.pullback τ₁ = S'.pullback τ₂ :=
    ((hfun ℂ).eq_pullback_of_surjective t₁ (smooth_affineCoverFst Y.left)
      (surjective_affineCoverFst Y.left)).symm.trans
      ((hfun ℂ).eq_pullback_of_surjective t₂ (smooth_affineCoverSnd Y.left)
        (surjective_affineCoverSnd Y.left))
  have hp : T'.IsPrincipalizedBy S' := hBP ℂ T'
  have hCenters : S'.IsSmooth f' := fun i ↦ (hp.hasSmoothSncCenters i).1
  have : @SmoothOfRelativeDimension n T'.X.left _ f' := ‹SmoothOfRelativeDimension n f'›
  have : SmoothOfRelativeDimension n (S'.composite ≫ f') :=
    _root_.AlgebraicGeometry.IsSmooth.smoothOfRelativeDimension_stageMap (n := n) hCenters
      (Fin.last S'.length)
  have hIso' : IsIso (S'.composite ∣_ (g ⁻¹ᵁ V)) := by
    have h := hp.isIso_restrict
    have hE : T'.E.singularLocus = ⊥ := by
      change (Scheme.DivisorFamily.empty _).singularLocus = ⊥
      simp [Scheme.DivisorFamily.singularLocus, Scheme.DivisorFamily.empty]
    rw [hE, sup_bot_eq] at h
    change IsIso (S'.composite ∣_ (I.comap g).support.compl) at h
    rw [complement_support_comap_vanishingIdeal g V] at h
    exact h
  have hSnc' := isStrictNormalCrossingsComplement_of_sncIdeal
    (S'.composite ≫ f') n ((I.comap g).comap S'.composite) hp.isIdealOfSncDivisor
    (S'.composite ⁻¹ᵁ (g ⁻¹ᵁ V)) (complement_support_comap_comap_vanishingIdeal S'.composite g V)
  obtain ⟨S, hS⟩ := Scheme.BlowUpSequence.exists_pullback_eq_of_kernelPair
    g hg hgs τ₁ τ₂ sq S' hagree
  have hcart : ∃ q : (S.pullback g).last ⟶ S.last,
      IsPullback q (S.pullback g).composite S.composite g := by
    change ∃ q : (S.pullback g).stage (Fin.last (S.pullback g).length) ⟶ S.last,
      IsPullback q ((S.pullback g).stageMap (Fin.last (S.pullback g).length)) S.composite g
    rw [← pullbackStageIdx_last S g]
    exact ⟨_, isPullback_pullbackStageHom S g (Fin.last S.length)⟩
  rw [hS] at hcart
  obtain ⟨q, hq⟩ := hcart
  have hSmooth' : Smooth (S'.composite ≫ f') := SmoothOfRelativeDimension.smooth n _
  have ⟨hSmooth, hIso, hSnc⟩ := principalization_openDescent Y.hom hq V hSmooth' hIso' hSnc'
  exact ⟨Over.mk (S.composite ≫ Y.hom), hSmooth, Over.homMk S.composite rfl,
    S.isProper_composite, hIso, hSnc⟩

/-- Proof of `PrincipalizationStatement`: principalization in the form of supports over `ℂ`,
from Kollár's Theorem 35 with empty boundary (the copy's
`AlgebraicGeometry.exists_functorial_principalization`). -/
theorem principalization : PrincipalizationStatement :=
  principalization_of_constantRelativeDimension principalization_constantRelativeDimension

end Langlands.AlgebraicGeometry
