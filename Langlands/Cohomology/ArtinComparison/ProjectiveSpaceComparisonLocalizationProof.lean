import Langlands.Cohomology.ArtinComparison.ComplexModuleOpenRestriction
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceComparisonLocalization

/-! # Proof that the direct-image comparison for relative projective space is local on the base -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Limits

namespace Langlands.Cohomology.ArtinComparison

variable {X Y X' Y' : Over (Spec (.of ℂ))}

/-- The direct-image comparison depends only on the morphism. -/
theorem SectionsBijectiveOn.complexModuleDirectImageComparison_congr {f g : X ⟶ Y} (h : f = g)
    {F : X.left.Modules} {V : Opens (complexPoints Y)}
    (hf : SectionsBijectiveOn ((complexModuleDirectImageComparison f).app F) V) :
    SectionsBijectiveOn ((complexModuleDirectImageComparison g).app F) V := by
  subst h
  exact hf

/-- Restriction of the direct-image comparison to an open immersion of the base. Let
`π' ≫ j = j' ≫ π` be a commutative square of complex schemes in which `j` and `j'` are open
immersions and the preimage under `π` of the image of `j` lies in the image of `j'`. If the
comparison for `π'` is invertible at the pullback of `F` along `j'`, then the comparison for `π`
at `F` is bijective on the sections over the opens inside the complex points of the image
of `j`. -/
theorem complexModuleDirectImageComparison_sectionsBijectiveOn_of_square (π : X ⟶ Y)
    (π' : X' ⟶ Y') (j : Y' ⟶ Y) (j' : X' ⟶ X) [IsOpenImmersion j.left]
    [IsOpenImmersion j'.left] (w : π' ≫ j = j' ≫ π)
    (hr : π.left ⁻¹ᵁ j.left.opensRange ≤ j'.left.opensRange) (F : X.left.Modules)
    (hF : IsIso ((complexModuleDirectImageComparison π').app
      ((Scheme.Modules.pullback j'.left).obj F))) :
    SectionsBijectiveOn ((complexModuleDirectImageComparison π).app F)
      (complexZariskiOpen Y j.left.opensRange) := by
  let G := (Scheme.Modules.pullback j'.left).obj F
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j'.left).unit.app F
  have hle : (Opens.map (complexPointMap π)).obj (complexZariskiOpen Y j.left.opensRange) ≤
      complexZariskiOpen X (π.left ⁻¹ᵁ j.left.opensRange) := fun x hx =>
    (complexZariskiOpen_mem_map π).mp hx
  have hle' : (Opens.map (complexPointMap π)).obj (complexZariskiOpen Y j.left.opensRange) ≤
      complexZariskiOpen X j'.left.opensRange :=
    hle.trans (complexZariskiOpen_mono X hr)
  -- The comparison for `π' ≫ j` at `G`.
  have h₁ : SectionsBijectiveOn ((complexModuleDirectImageComparison (π' ≫ j)).app G)
      (complexZariskiOpen Y j.left.opensRange) := by
    rw [complexModuleDirectImageComparison_comp]
    simp only [NatTrans.comp_app, TwoSquare.hComp_app, Functor.whiskerLeft_app]
    refine SectionsBijectiveOn.comp (SectionsBijectiveOn.comp
      (complexModuleDirectImageComparison_app_sectionsBijectiveOn j _)
      (@sectionsBijectiveOn_of_isIso _ _ _ _ _ (Functor.map_isIso _ _) _))
      (@sectionsBijectiveOn_of_isIso _ _ _ _ _ inferInstance _)
  -- The comparison for `j' ≫ π` at `G`, and then for `π` at `j'_* G`.
  have h₂ := h₁.complexModuleDirectImageComparison_congr w
  rw [complexModuleDirectImageComparison_comp] at h₂
  simp only [NatTrans.comp_app, TwoSquare.hComp_app, Functor.whiskerLeft_app] at h₂
  have h₃ := (h₂.of_comp_right (@sectionsBijectiveOn_of_isIso _ _ _ _ _ inferInstance _)).of_comp_right
    (SectionsBijectiveOn.complexModulePushforward π
      ((complexModuleDirectImageComparison_app_sectionsBijectiveOn j' G).mono hle'))
  -- Naturality of the comparison for `π` along the unit `F ⟶ j'_* j'^* F`.
  have hη : SectionsBijectiveOn η (π.left ⁻¹ᵁ j.left.opensRange) :=
    (pullbackPushforwardAdjunction_unit_sectionsBijectiveOn j'.left F).mono hr
  have h₄ := SectionsBijectiveOn.of_eq ((complexModuleDirectImageComparison π).naturality η)
    (SectionsBijectiveOn.comp
      (SectionsBijectiveOn.analytification (SectionsBijectiveOn.schemePushforward π.left hη)) h₃)
  exact h₄.of_comp_right (SectionsBijectiveOn.complexModulePushforward π
    ((SectionsBijectiveOn.analytification hη).mono hle))

/-- The morphism `ℙⁿ_U ⟶ ℙⁿ_Y` of complex schemes, the base change of `U ⟶ Y`. -/
def complexProjectiveSpaceOpenMap (n : ℕ) (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens) :
    complexProjectiveSpace n (Over.mk (U.ι ≫ Y.hom)) ⟶ complexProjectiveSpace n Y :=
  Over.homMk (projectiveSpaceOverMap n U.ι) (by
    change projectiveSpaceOverMap n U.ι ≫ (pullback.fst _ _ ≫ Y.hom) =
      pullback.fst _ _ ≫ (U.ι ≫ Y.hom)
    rw [← Category.assoc, projectiveSpaceOverMap_fst, Category.assoc])

instance (n : ℕ) (Y : Over (Spec (.of ℂ))) (U : Y.left.Opens) :
    IsOpenImmersion (complexProjectiveSpaceOpenMap n Y U).left :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (isPullback_projectiveSpaceOverMap n U.ι).flip (inferInstanceAs (IsOpenImmersion U.ι))

theorem complexProjectiveSpaceOpenMap_opensRange (n : ℕ) (Y : Over (Spec (.of ℂ)))
    (U : Y.left.Opens) :
    (complexProjectiveSpaceProjection n Y).left ⁻¹ᵁ U ≤
      (complexProjectiveSpaceOpenMap n Y U).left.opensRange := by
  intro x hx
  let sq := isPullback_projectiveSpaceOverMap n U.ι
  have hx' : x ∈ Set.range (pullback.fst (pullback.fst (terminal.from Y.left)
      (terminal.from (projectiveSpaceAtUniverse.{0} n))) U.ι) := by
    rw [IsOpenImmersion.range_pullbackFst, Scheme.Opens.opensRange_ι]
    exact hx
  obtain ⟨z, rfl⟩ := hx'
  have e : sq.isoPullback.inv ≫ projectiveSpaceOverMap n U.ι = pullback.fst _ _ := by
    rw [Iso.inv_comp_eq]
    exact sq.isoPullback_hom_fst.symm
  refine ⟨sq.isoPullback.inv z, ?_⟩
  change (sq.isoPullback.inv ≫ projectiveSpaceOverMap n U.ι) z = _
  rw [e]

/-- Locality on the base of the direct-image comparison for relative projective space. -/
theorem projectiveSpaceComparisonLocalization : ProjectiveSpaceComparisonLocalizationStatement := by
  intro Y _ _ n F H
  apply isIso_of_forall_exists_sectionsBijectiveOn
  intro y
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := complexPointToScheme Y y) (U := ⊤) trivial
  let j : Over.mk (U.ι ≫ Y.hom) ⟶ Y := Over.homMk U.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have w : complexProjectiveSpaceProjection n (Over.mk (U.ι ≫ Y.hom)) ≫ j =
      complexProjectiveSpaceOpenMap n Y U ≫ complexProjectiveSpaceProjection n Y := by
    ext : 1
    exact (projectiveSpaceOverMap_fst n U.ι).symm
  have hr : (complexProjectiveSpaceProjection n Y).left ⁻¹ᵁ j.left.opensRange ≤
      (complexProjectiveSpaceOpenMap n Y U).left.opensRange := by
    change _ ⁻¹ᵁ U.ι.opensRange ≤ _
    rw [Scheme.Opens.opensRange_ι]
    exact complexProjectiveSpaceOpenMap_opensRange n Y U
  have h := complexModuleDirectImageComparison_sectionsBijectiveOn_of_square
    (complexProjectiveSpaceProjection n Y) (complexProjectiveSpaceProjection n _) j
    (complexProjectiveSpaceOpenMap n Y U) w hr F (H U hU)
  change SectionsBijectiveOn _ (complexZariskiOpen Y U.ι.opensRange) at h
  rw [Scheme.Opens.opensRange_ι] at h
  exact ⟨complexZariskiOpen Y U, hyU, h⟩

end Langlands.Cohomology.ArtinComparison
