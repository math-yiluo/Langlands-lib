import Langlands.AlgebraicGeometry.AlgebraicSpace.GroupChartDifference
import Langlands.AlgebraicGeometry.ConnectedEtaleCoverRefinement
import Langlands.AlgebraicGeometry.SectionComponentOpennessProof
import Langlands.AlgebraicGeometry.SectionComponentBaseChange
import Langlands.AlgebraicGeometry.EtaleEquivalenceRelationPresentation
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # A pointed étale chart near the unit over a local base -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1})

/-- An affine étale chart of a group presheaf and a lift of the unit along an affine
surjective étale cover of the base. -/
structure PointedGroupChart where
  source : Over S
  map : (schemeYoneda S).obj source ⟶ G ⋙ forget GrpCat
  isEtale : IsEtale map
  sourceAffine : IsAffine source.left
  sourceSmooth : Smooth source.hom
  cover : Over S
  coverAffine : IsAffine cover.left
  coverEtale : Etale cover.hom
  coverSurjective : Surjective cover.hom
  unitLift : cover ⟶ source
  map_unitLift : map.app (op cover) ⟨unitLift⟩ = 1

variable {G}

/-- The unit as a morphism from the functor of points of the base scheme. -/
def groupPresheafUnit : (schemeYoneda S).obj (Over.mk (𝟙 S)) ⟶ G ⋙ forget GrpCat where
  app T := ↾fun _ ↦ (1 : G.obj T)
  naturality {T W} f := by
    ext
    change (1 : G.obj W) = G.map f (1 : G.obj T)
    exact (map_one (G.map f).hom).symm

@[simp]
theorem groupPresheafUnit_app {T : (Over S)ᵒᵖ}
    (x : ((schemeYoneda S).obj (Over.mk (𝟙 S))).obj T) :
    (groupPresheafUnit (G := G)).app T x = 1 :=
  rfl

/-- Over a local spectrum, a smooth étale atlas gives a pointed chart by choosing affine
opens around a lift of the unit over the closed point. -/
theorem nonempty_pointedGroupChart_of_atlas {R : Type u} [CommRing R] [IsLocalRing R]
    {G : (Over (Spec (.of R)))ᵒᵖ ⥤ GrpCat.{u + 1}} {U : Over (Spec (.of R))}
    (a : (schemeYoneda _).obj U ⟶ G ⋙ forget GrpCat) (ha : IsEtale a)
    (hSurj : IsSurjective a) [Smooth U.hom] : Nonempty (PointedGroupChart G) := by
  let S := Spec (CommRingCat.of R)
  let e := groupPresheafUnit (G := G)
  let r := Functor.relativelyRepresentable.fst' ha.representable e
  let p := ha.rep.snd e
  have sq := Functor.relativelyRepresentable.isPullback' ha.representable e
  have hp := ha.projection e _ p sq
  have hs := hSurj.projection e _ p sq
  let W := ha.rep.pullback e
  have hp' : p.left = W.hom := by simpa [e, W] using Over.w p
  have : Etale W.hom := hp' ▸ hp
  obtain ⟨w, hw⟩ := hs.surj (IsLocalRing.closedPoint R)
  obtain ⟨V, hV, hv, -⟩ := exists_isAffineOpen_mem_and_subset
    (x := r.left w) (U := ⊤) trivial
  let B₀ : W.left.Opens := ⟨r.left ⁻¹' (V : Set U.left), V.isOpen.preimage r.left.continuous⟩
  obtain ⟨B', hB', hwB', hB⟩ := exists_isAffineOpen_mem_and_subset (U := B₀) (x := w) hv
  let A : Over S := Over.mk (V.ι ≫ U.hom)
  let B : Over S := Over.mk (B'.ι ≫ W.hom)
  let i : A ⟶ U := Over.homMk V.ι
  let j : B ⟶ W := Over.homMk B'.ι
  have hRange : Set.range (B'.ι ≫ r.left) ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨b, rfl⟩
    exact hB b.property
  let s₀ := IsOpenImmersion.lift V.ι (B'.ι ≫ r.left) hRange
  have hs₀ : s₀ ≫ A.hom = B.hom := by
    change s₀ ≫ V.ι ≫ U.hom = B'.ι ≫ W.hom
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Over.w r]
  let s : B ⟶ A := Over.homMk s₀ hs₀
  have hsFac : s ≫ i = j ≫ r := by
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac _ _ _
  have hUnit : a.app (op B) ⟨j ≫ r⟩ = 1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op B)) ⟨j⟩
  have : Etale B.hom := inferInstanceAs (Etale (B'.ι ≫ W.hom))
  have hBs : Surjective B.hom := by
    apply Langlands.AlgebraicGeometry.surjective_of_isOpenMap_of_closedPoint_mem
      B.hom B.hom.isOpenMap
    refine ⟨⟨w, hwB'⟩, ?_⟩
    change W.hom w = IsLocalRing.closedPoint R
    rwa [← hp']
  refine ⟨⟨A, (schemeYoneda S).map i ≫ a, (isEtale_map i (inferInstanceAs (Etale V.ι))).comp ha,
    hV, inferInstanceAs (Smooth (V.ι ≫ U.hom)), B, hB', ‹Etale B.hom›, hBs, s, ?_⟩⟩
  change a.app (op B) ⟨s ≫ i⟩ = 1
  rwa [hsFac]

namespace PointedGroupChart

variable (c : PointedGroupChart G)

/-- The chart over the étale cover of the base. -/
abbrev projection : (c.source ⊗ c.cover).left ⟶ c.cover.left :=
  (snd c.source c.cover).left

/-- The lifted unit supplies a section of the chart over the étale cover. -/
abbrev sectionMap : c.cover.left ⟶ (c.source ⊗ c.cover).left :=
  (lift c.unitLift (𝟙 c.cover)).left

theorem sectionMap_projection : c.sectionMap ≫ c.projection = 𝟙 _ :=
  congrArg Over.Hom.left (lift_snd c.unitLift (𝟙 c.cover))

variable [IsAffine S]

/-- The open formed by the components of the fibres through the lifted unit. -/
def sectionComponent : (c.source ⊗ c.cover).left.Opens := by
  have : Smooth c.source.hom := c.sourceSmooth
  have : Smooth c.projection := inferInstanceAs
    (Smooth (pullback.snd c.source.hom c.cover.hom))
  have : IsAffine c.source.left := c.sourceAffine
  have : IsAffine c.cover.left := c.coverAffine
  have : IsAffineHom c.projection := inferInstanceAs
    (IsAffineHom (pullback.snd c.source.hom c.cover.hom))
  have : IsAffine (c.source ⊗ c.cover).left :=
    isAffine_of_isAffineHom c.projection
  have hred := Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth
    c.projection
  exact ⟨SectionComponent.componentSet c.projection c.sectionMap c.sectionMap_projection,
    SectionComponent.flatFinitePresentationOpenness _ _ _ _ _
      inferInstance inferInstance inferInstance inferInstance hred⟩

/-- The section-component open regarded as a scheme over the original base. -/
def componentSource : Over S := Over.mk (c.sectionComponent.ι ≫ (c.source ⊗ c.cover).hom)

/-- The map from the section-component open to the original affine chart. -/
def componentInclusion : c.componentSource ⟶ c.source :=
  Over.homMk (c.sectionComponent.ι ≫ (fst c.source c.cover).left)

/-- The restriction of the chart to the component open over the étale cover. -/
def componentMap : (schemeYoneda S).obj c.componentSource ⟶ G ⋙ forget GrpCat :=
  (schemeYoneda S).map c.componentInclusion ≫ c.map

theorem componentInclusion_etale : Etale c.componentInclusion.left := by
  have : Etale c.cover.hom := c.coverEtale
  exact inferInstanceAs (Etale (c.sectionComponent.ι ≫
    pullback.fst c.source.hom c.cover.hom))

theorem componentMap_etale : IsEtale c.componentMap :=
  (isEtale_map _ c.componentInclusion_etale).comp c.isEtale

theorem componentSource_smooth : Smooth c.componentSource.hom := by
  have : Smooth c.source.hom := c.sourceSmooth
  have : Etale c.componentInclusion.left := c.componentInclusion_etale
  rw [← Over.w c.componentInclusion]
  infer_instance

/-- The chart component is quasi-compact over a locally noetherian base. -/
theorem componentSource_compactSpace [IsLocallyNoetherian S] :
    CompactSpace c.componentSource.left := by
  have : Smooth c.source.hom := c.sourceSmooth
  have : Etale c.cover.hom := c.coverEtale
  have : IsAffine c.source.left := c.sourceAffine
  have : IsAffine c.cover.left := c.coverAffine
  have : Smooth (c.source ⊗ c.cover).hom := inferInstanceAs
    (Smooth (pullback.fst c.source.hom c.cover.hom ≫ c.source.hom))
  have : CompactSpace (c.source ⊗ c.cover).left :=
    inferInstanceAs (CompactSpace (Limits.pullback c.source.hom c.cover.hom : Scheme.{u}))
  have : IsLocallyNoetherian (c.source ⊗ c.cover).left :=
    LocallyOfFiniteType.isLocallyNoetherian (c.source ⊗ c.cover).hom
  have : IsNoetherian (c.source ⊗ c.cover).left := {}
  have : NoetherianSpace c.componentSource.left :=
    c.sectionComponent.ι.isOpenEmbedding.isInducing.noetherianSpace
  infer_instance

end PointedGroupChart

end Langlands.AlgebraicGeometry.AlgebraicSpace
