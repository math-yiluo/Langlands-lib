import Langlands.AlgebraicGeometry.AlgebraicSpace.PointedGroupChart
import Langlands.AlgebraicGeometry.AlgebraicSpace.RepresentedChartRestriction

/-! # The pointed chart in a represented field fibre -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AlgebraicGeometry.AlgebraicSpace.PointedGroupChart

open Langlands.GroupScheme.RelativeIdentityComponent
open Langlands.GroupScheme.IdentityComponent

variable {S : Scheme.{u}} [IsAffine S] {G : (Over S)ᵒᵖ ⥤ GrpCat.{u + 1}}
variable (c : PointedGroupChart G)

private abbrev fullMap :
    (schemeYoneda S).obj (c.source ⊗ c.cover) ⟶ G ⋙ forget GrpCat :=
  (schemeYoneda S).map (fst c.source c.cover) ≫ c.map

private abbrev sectionOver : c.cover ⟶ c.source ⊗ c.cover :=
  lift c.unitLift (𝟙 c.cover)

private abbrev componentOpenInclusion : c.componentSource ⟶ c.source ⊗ c.cover :=
  Over.homMk c.sectionComponent.ι

variable {K : Type u} [Field K] (t : Spec (.of K) ⟶ S) {Q : Over (Spec (.of K))}
variable (r : ((restrictPresheaf t).obj (G ⋙ forget GrpCat)).RepresentableBy Q)

omit [IsAffine S] in
private theorem baseChange_sectionOver_comp_fullMap :
    letI := (representedGroup t r).grp
    (Over.pullback t).map c.sectionOver ≫ restrictedChartHom t r c.fullMap = 1 := by
  let : GrpObj Q := (representedGroup t r).grp
  let W := (Over.pullback t).obj c.cover
  let b := ((Over.mapPullbackAdj t).homEquiv W c.cover).symm (𝟙 W)
  let q := representedGroupHom t r W
  have hAdj : ((Over.mapPullbackAdj t).homEquiv W _).symm
      ((Over.pullback t).map c.sectionOver) = b ≫ c.sectionOver := by
    simpa only [Category.id_comp] using
      (Over.mapPullbackAdj t).homEquiv_naturality_right_symm (𝟙 W) c.sectionOver
  apply r.homEquiv.injective
  rw [homEquiv_comp_restrictedChartHom]
  change c.map.app _ ⟨((Over.mapPullbackAdj t).homEquiv W _).symm
      ((Over.pullback t).map c.sectionOver) ≫ fst c.source c.cover⟩ = q 1
  rw [map_one, hAdj, Category.assoc, lift_fst]
  have h := c.map.naturality_apply b.op ⟨c.unitLift⟩
  change c.map.app _ ⟨b ≫ c.unitLift⟩ =
    G.map b.op (c.map.app (op c.cover) ⟨c.unitLift⟩) at h
  rw [c.map_unitLift, map_one] at h
  exact h

/-- In a represented field fibre, the image of the section-component chart lies in the
identity component and contains the identity. -/
theorem range_restrictedComponentMap :
    let H := representedGroup t r
    Set.range (restrictedChartHom t r c.componentMap).left ⊆ identitySet H ∧
      identityPoint H ∈ Set.range (restrictedChartHom t r c.componentMap).left := by
  let H := representedGroup t r
  let : GrpObj Q := H.grp
  let W := (Over.pullback t).obj c.cover
  let p := ((Over.pullback t).map (snd c.source c.cover)).left
  let e := ((Over.pullback t).map c.sectionOver).left
  let f := restrictedChartHom t r c.fullMap
  let j := (Over.pullback t).map c.componentOpenInclusion
  let g := pullback.fst (c.source ⊗ c.cover).hom t
  let b := pullback.fst c.cover.hom t
  have hpb : IsPullback g p c.projection b := (overPullback_isPullback t
    (snd c.source c.cover)).flip
  have hsec : e ≫ g = b ≫ c.sectionMap := (overPullback_isPullback t c.sectionOver).w
  have hep : e ≫ p = 𝟙 W.left := by
    rw [← Over.comp_left, ← (Over.pullback t).map_comp, lift_snd,
      (Over.pullback t).map_id, Over.id_left]
  have hpf : Smooth c.projection := by
    have : Smooth c.source.hom := c.sourceSmooth
    exact inferInstanceAs (Smooth (pullback.snd c.source.hom c.cover.hom))
  have hC : Set.range j.left = SectionComponent.componentSet p e hep := by
    rw [range_of_isPullback (overPullback_isPullback t c.componentOpenInclusion)]
    change g ⁻¹' Set.range c.sectionComponent.ι = _
    rw [Scheme.Opens.range_ι]
    exact SectionComponent.preimage_componentSet_of_isPullback_locallyOfFiniteType hpb hsec
  have hcf : restrictedChartHom t r c.componentMap = j ≫ f := by
    rw [restrictedChartHom_naturality]
    congr 1
  have hfUnit (w : W.left) : f.left (e w) = identityPoint H := by
    change (e ≫ f.left) w = _
    rw [← Over.comp_left, baseChange_sectionOver_comp_fullMap c t r, Hom.one_def]
    exact unit_left_apply H _
  change Set.range (restrictedChartHom t r c.componentMap).left ⊆ identitySet H ∧
    identityPoint H ∈ Set.range (restrictedChartHom t r c.componentMap).left
  rw [hcf]
  constructor
  · rintro _ ⟨z, rfl⟩
    obtain ⟨w, y, hy, hz⟩ := hC ▸ Set.mem_range_self (f := j.left) z
    have h := (p.fiberι w ≫ f.left).continuous.mapsTo_connectedComponent
      (SectionComponent.fiberPoint p e hep w) hy
    change f.left (p.fiberι w y) ∈
      connectedComponent (f.left (p.fiberι w (SectionComponent.fiberPoint p e hep w))) at h
    rwa [SectionComponent.fiberι_fiberPoint, hfUnit, hz] at h
  · have : Surjective c.cover.hom := c.coverSurjective
    have : Surjective W.hom := inferInstanceAs (Surjective (pullback.snd c.cover.hom t))
    obtain ⟨w, -⟩ := W.hom.surjective (IsLocalRing.closedPoint K)
    obtain ⟨z, hz⟩ := hC.symm ▸ SectionComponent.section_mem_componentSet p e hep w
    refine ⟨z, ?_⟩
    change f.left (j.left z) = identityPoint H
    rw [hz, hfUnit]

end Langlands.AlgebraicGeometry.AlgebraicSpace.PointedGroupChart
