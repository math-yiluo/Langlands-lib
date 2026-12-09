import Langlands.Cohomology.ArtinComparison.SheafOfModulesSectionsBijective
import Langlands.Cohomology.ArtinComparison.PullbackOverOpens
import Langlands.Cohomology.ArtinComparison.ComplexModuleDirectImageUnit
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicOpenImmersion

/-! # Direct-image comparisons of open immersions over their images -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Cohomology.ArtinComparison

section General

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Restriction of sections between equal opens is bijective. -/
theorem sheafOfModules_map_bijective_of_ge (P : SheafOfModules.{u} R) {W W' : Opens T}
    (i : W ⟶ W') (h : W' ≤ W) : Function.Bijective (P.val.map i.op).hom := by
  have : IsIso i := ⟨⟨homOfLE h, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact presheafOfModules_map_bijective P.val i.op

end General

section Pullback

variable {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Y.Sheaf RingCat.{u}} {R : X.Sheaf RingCat.{u}}
  (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat p).obj R)

set_option backward.isDefEq.respectTransparency.types false in
/-- Inverse image of sheaves of modules along a continuous map: if `ψ` is bijective on the
sections over the opens inside `U`, its inverse image is bijective on the sections over the
opens inside the preimage of `U`. -/
theorem SectionsBijectiveOn.pullback {M N : SheafOfModules.{u} S} {ψ : M ⟶ N} {U : Opens Y}
    (h : SectionsBijectiveOn ψ U) :
    SectionsBijectiveOn ((SheafOfModules.pullback.{u} (F := Opens.map p)
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X) φ).map ψ)
      ((Opens.map p).obj U) := by
  have h₁ : IsIso ((SheafOfModules.overFunctor S U).map ψ) := by
    rw [sheafOfModules_isIso_iff_bijective]
    rintro ⟨W⟩
    exact h W.left (leOfHom W.hom)
  have h₂ : IsIso ((SheafOfModules.pullback.{u} (F := Opens.map p)
      (J := Opens.grothendieckTopology Y) (K := Opens.grothendieckTopology X) φ ⋙
        SheafOfModules.overFunctor R ((Opens.map p).obj U)).map ψ) :=
    (NatIso.isIso_map_iff (pullbackOverOpensIso φ U) ψ).mpr
      (inferInstanceAs (IsIso ((SheafOfModules.pullback.{u} (ringMapOverOpens φ U)).map
        ((SheafOfModules.overFunctor S U).map ψ))))
  intro W hW
  exact (sheafOfModules_isIso_iff_bijective _).mp h₂ (op (Over.mk (homOfLE hW)))

end Pullback

section Scheme

/-- Direct image of modules along a morphism of schemes. -/
theorem SectionsBijectiveOn.schemePushforward {X Y : Scheme.{u}} (f : X ⟶ Y) {M N : X.Modules}
    {φ : M ⟶ N} {V : Y.Opens} (h : SectionsBijectiveOn φ (f ⁻¹ᵁ V)) :
    SectionsBijectiveOn ((Scheme.Modules.pushforward f).map φ) V := fun W hW =>
  h (f ⁻¹ᵁ W) ((Opens.map f.base).monotone hW)

/-- For an open immersion `f`, the unit `M ⟶ f_* f^* M` of inverse and direct image of
modules is bijective on the sections over the opens inside the image of `f`. -/
theorem pullbackPushforwardAdjunction_unit_sectionsBijectiveOn {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsOpenImmersion f] (M : Y.Modules) :
    SectionsBijectiveOn ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M)
      f.opensRange := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction f)]
  refine SectionsBijectiveOn.comp (fun W hW => ?_)
    (@sectionsBijectiveOn_of_isIso _ _ _ _ ((Scheme.Modules.pushforward f).mapIso
      (((Scheme.Modules.restrictAdjunction f).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction f)).app M)).hom (Iso.isIso_hom _) _)
  change Function.Bijective (M.val.map (homOfLE (f.image_preimage_le W)).op).hom
  refine sheafOfModules_map_bijective_of_ge M _ ?_
  rw [f.image_preimage_eq_opensRange_inf]
  exact le_inf hW le_rfl

end Scheme

variable {X Y : Over (Spec (.of ℂ))}

/-- Analytification of modules: if `ψ` is bijective on the sections over the opens inside
`U`, its analytification is bijective on the sections over the opens inside `U(ℂ)`. -/
theorem SectionsBijectiveOn.analytification {M N : X.left.Modules} {ψ : M ⟶ N}
    {U : X.left.Opens} (h : SectionsBijectiveOn ψ U) :
    SectionsBijectiveOn ((complexModuleAnalytification X).map ψ) (complexZariskiOpen X U) :=
  SectionsBijectiveOn.pullback (complexAnalytificationRingMap X) h

/-- Direct image of holomorphic modules along the map of complex points. -/
theorem SectionsBijectiveOn.complexModulePushforward (f : X ⟶ Y)
    {M N : SheafOfModules.{0} (complexHolomorphicRings X)} {φ : M ⟶ N}
    {V : Opens (complexPoints Y)}
    (h : SectionsBijectiveOn φ ((Opens.map (complexPointMap f)).obj V)) :
    SectionsBijectiveOn ((complexModulePushforward f).map φ) V := fun _ hW =>
  h _ ((Opens.map (complexPointMap f)).monotone hW)

section OpenImmersion

variable (j : X ⟶ Y) [IsOpenImmersion j.left]

theorem isOpenEmbedding_complexPointMap : IsOpenEmbedding (complexPointMap j) :=
  isOpenEmbedding_schemePointMap ℂ ℂ j

/-- The complex points over the image of an open immersion lie in the image of the
complex points. -/
theorem complexZariskiOpen_opensRange_subset :
    (complexZariskiOpen Y j.left.opensRange : Set (complexPoints Y)) ⊆
      Set.range (complexPointMap j) := by
  intro y hy
  change RingPoint ℂ Y ℂ at y
  change ((rationalPointEquiv ℂ Y).symm y).left (IsLocalRing.closedPoint ℂ) ∈
    j.left.opensRange at hy
  erw [rationalPointEquiv_symm_left] at hy
  have hr : Set.range y.left.base ⊆ Set.range j.left.base := by
    have := (range_subset_open_iff_closedPoint ℂ Y ℂ j.left.opensRange y).mpr hy
    simpa using this
  let q : Spec (CommRingCat.of ℂ) ⟶ X.left := IsOpenImmersion.lift j.left y.left hr
  have hq : q ≫ j.left = y.left := IsOpenImmersion.lift_fac j.left y.left hr
  let x : RingPoint ℂ X ℂ := Over.homMk q (by
    change q ≫ X.hom = Spec.algebraMap ℂ ℂ
    rw [← Over.w j, ← Category.assoc, hq]
    exact Over.w y)
  exact ⟨x, RingPoint.ext _ hq⟩

/-- The point of the source over a point in the image of the map of complex points. -/
def complexPointPreimage {y : complexPoints Y} (hy : y ∈ Set.range (complexPointMap j)) :
    complexPoints X :=
  hy.choose

omit [IsOpenImmersion j.left] in
theorem complexPointMap_complexPointPreimage {y : complexPoints Y}
    (hy : y ∈ Set.range (complexPointMap j)) :
    complexPointMap j (complexPointPreimage j hy) = y :=
  hy.choose_spec

theorem complexPointPreimage_complexPointMap (x : complexPoints X)
    (hx : complexPointMap j x ∈ Set.range (complexPointMap j)) :
    complexPointPreimage j hx = x :=
  (isOpenEmbedding_complexPointMap j).injective (complexPointMap_complexPointPreimage j hx)

theorem mem_range_of_mem_complexPointImage {V : Opens (complexPoints X)}
    {y : complexPoints Y} (hy : y ∈ (isOpenEmbedding_complexPointMap j).functor.obj V) :
    y ∈ Set.range (complexPointMap j) := by
  obtain ⟨x, -, rfl⟩ := hy
  exact ⟨x, rfl⟩

theorem complexPointPreimage_mem {V : Opens (complexPoints X)} {y : complexPoints Y}
    (hy : y ∈ Set.range (complexPointMap j))
    (hyV : y ∈ (isOpenEmbedding_complexPointMap j).functor.obj V) :
    complexPointPreimage j hy ∈ V := by
  obtain ⟨x, hx, rfl⟩ := hyV
  rw [complexPointPreimage_complexPointMap]
  exact hx

/-- Transport of scalar holomorphic functions from an open of the complex points of the source
to its image, through the inverse of the map of complex points. -/
def complexHolomorphicImageSections (V : Opens (complexPoints X)) :
    complexHolomorphicSections X V →ₐ[ℂ]
      complexHolomorphicSections Y ((isOpenEmbedding_complexPointMap j).functor.obj V) where
  toFun g := ⟨fun y => g.1 ⟨complexPointPreimage j (mem_range_of_mem_complexPointImage j y.2),
      complexPointPreimage_mem j _ y.2⟩, by
    have hJ := isOpenEmbedding_complexPointMap j
    rintro ⟨y, hyV⟩
    obtain ⟨x, hx, rfl⟩ := hyV
    obtain ⟨g₀, hg₀, hev⟩ := g.2 ⟨x, hx⟩
    have : Nonempty (complexPoints X) := ⟨x⟩
    refine ⟨g₀ ∘ Function.invFun (complexPointMap j), ?_, ?_⟩
    · apply IsComplexAnalyticAt.of_openImmersion_pullback j
      have e : (g₀ ∘ Function.invFun (complexPointMap j)) ∘
          (schemePointTopCatFunctor ℂ ℂ).map j = g₀ := by
        funext z
        exact congrArg g₀ (Function.leftInverse_invFun hJ.injective z)
      rw [e]
      exact hg₀
    · rw [← hJ.map_nhds_eq x, Filter.eventually_map]
      filter_upwards [hev] with z hz hzV
      have hzV' : z ∈ V := by
        obtain ⟨w, hw, he⟩ := hzV
        rwa [← hJ.injective he]
      change g.1 ⟨_, _⟩ = g₀ (Function.invFun (complexPointMap j) (complexPointMap j z))
      rw [Function.leftInverse_invFun hJ.injective z, ← hz hzV']
      exact congrArg g.1 (Subtype.ext (complexPointPreimage_complexPointMap j z _))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance complexPointImage_isContinuous :
    (isOpenEmbedding_complexPointMap j).functor.IsContinuous
      (Opens.grothendieckTopology (complexPoints X))
      (Opens.grothendieckTopology (complexPoints Y)) :=
  (isOpenEmbedding_complexPointMap j).functor_isContinuous

/-- The scalar holomorphic sheaf of the source maps to the restriction of the scalar
holomorphic sheaf of the target along the image functor of the map of complex points. -/
def complexHolomorphicImageRingMap : complexHolomorphicRings X ⟶
    ((isOpenEmbedding_complexPointMap j).functor.sheafPushforwardContinuous RingCat
      (Opens.grothendieckTopology (complexPoints X))
      (Opens.grothendieckTopology (complexPoints Y))).obj (complexHolomorphicRings Y) where
  hom :=
    { app := fun V => RingCat.ofHom (complexHolomorphicImageSections j V.unop).toRingHom
      naturality := fun _ _ _ => rfl }

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the complex points of the source of an open immersion, computed as the
direct image along the image functor, is left adjoint to the direct image of holomorphic
modules. -/
def complexModuleRestrictionAdjunction :
    SheafOfModules.pushforward.{0} (complexHolomorphicImageRingMap j) ⊣
      complexModulePushforward j := by
  refine SheafOfModules.pushforwardPushforwardAdj
    (isOpenEmbedding_complexPointMap j).isOpenMap.adjunction
    (complexHolomorphicImageRingMap j) (complexHolomorphicRingMap j) ?_ ?_
  · refine NatTrans.ext (funext fun U => RingCat.hom_ext (RingHom.ext fun f =>
      Subtype.ext (funext fun y => ?_)))
    change f.1 _ = f.1 _
    refine congrArg f.1 (Subtype.ext ?_)
    exact (complexPointMap_complexPointPreimage j _).symm
  · refine NatTrans.ext (funext fun V => RingCat.hom_ext (RingHom.ext fun g =>
      Subtype.ext (funext fun x => ?_)))
    change g.1 _ = g.1 _
    refine congrArg g.1 (Subtype.ext ?_)
    exact complexPointPreimage_complexPointMap j x.1 _

/-- For an open immersion `j`, the unit `N ⟶ jᵃⁿ_* jᵃⁿ^* N` of inverse and direct image of
holomorphic modules is bijective on the sections over the opens inside the complex points of
the image of `j`. -/
theorem complexModulePullbackPushforwardAdjunction_unit_sectionsBijectiveOn
    (N : SheafOfModules.{0} (complexHolomorphicRings Y)) :
    SectionsBijectiveOn ((complexModulePullbackPushforwardAdjunction j).unit.app N)
      (complexZariskiOpen Y j.left.opensRange) := by
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (complexModuleRestrictionAdjunction j)]
  refine SectionsBijectiveOn.comp (fun W hW => ?_)
    (@sectionsBijectiveOn_of_isIso _ _ _ _ _ inferInstance _)
  change Function.Bijective (N.val.map
    ((isOpenEmbedding_complexPointMap j).isOpenMap.adjunction.counit.app W).op).hom
  refine sheafOfModules_map_bijective_of_ge N _ ?_
  intro y hy
  obtain ⟨x, rfl⟩ := complexZariskiOpen_opensRange_subset j (hW hy)
  exact ⟨x, hy, rfl⟩

/-- For an open immersion `j`, the direct-image comparison `(j_* F)ᵃⁿ ⟶ jᵃⁿ_* (Fᵃⁿ)` is
bijective on the sections over the opens inside the complex points of the image of `j`. -/
theorem complexModuleDirectImageComparison_app_sectionsBijectiveOn (F : X.left.Modules) :
    SectionsBijectiveOn ((complexModuleDirectImageComparison j).app F)
      (complexZariskiOpen Y j.left.opensRange) := by
  rw [complexModuleDirectImageComparison_eq_mateEquiv]
  simp only [mateEquiv_apply, NatTrans.comp_app, Functor.comp_obj, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.id_comp, Category.comp_id]
  refine SectionsBijectiveOn.comp
    (complexModulePullbackPushforwardAdjunction_unit_sectionsBijectiveOn j _) ?_
  exact @sectionsBijectiveOn_of_isIso _ _ _ _ _ inferInstance _

end OpenImmersion

end Langlands.Cohomology.ArtinComparison
