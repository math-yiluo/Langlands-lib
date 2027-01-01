import Langlands.Endoscopy.Weighted.PinnedFrameChamber
import Langlands.GroupScheme.SimplyConnected.DerivedCoverSplitTorusProof
import Langlands.GroupScheme.SimplyConnected.CoverDynamicLift
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction

/-! # Lifting an integral torus to the covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme Langlands.Geometry.Building LocalGalois.Separable LocalDuality
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FrameLeviCover
variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} (B : FrameLeviCover i)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A maximal torus in the cover projecting into a maximally split
maximal torus of the ambient group contains a maximal split torus. -/
theorem maximal_cover {t : T.toGrp ⟶ G} (ht : IsMaximallySplitMaximalTorus t)
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {z : Z.toGrp ⟶ B.C}
    (hz : IsMaximalTorus z) (g : Z.toGrp ⟶ T.toGrp)
    (hg : z ≫ B.π ≫ B.d = g ≫ t) : IsMaximallySplitMaximalTorus z := by
  obtain ⟨S, s, r, hs, hr⟩ := ht.2
  obtain ⟨_, _, e, -, -, -, A, a, f, ha, -, -, he, -⟩ :=
    simplyConnectedDerivedCoverSplitTorus F G B.D B.C B.d B.π B.cover S s hs
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Mono B.d.hom.hom := B.cover.isDerivedSubgroup.1.mono_overHom
  have hle : SubgroupFunctor.range a ≤ SubgroupFunctor.range z := by
    rw [← maximalTorusCentralizer F B.C hC _ _ hz,
      ← B.cover.isSimplyConnectedCover.isCentralIsogeny.torusCentralizer_comap hz.1,
      ← torusCentralizer_comp_comap_of_mono _ B.d, ← SubgroupFunctor.range_comp_le_iff,
      ← SubgroupFunctor.range_comp_le_iff, Category.assoc, Category.assoc, he, hg, ← hr,
      ← Category.assoc]
    exact (SubgroupFunctor.range_comp_le _ t).trans
      (range_le_torusCentralizer_of_factor _ t g rfl)
  have rep : (SubgroupFunctor.range z).IsRepresentedBy z := ⟨hz.2.1.mono_overHom, rfl⟩
  exact ⟨hz, A, a, rep.factorHom a hle, ha, rep.factorHom_comp _ _⟩

theorem preimage_direction :
    ∃ u : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ B.P,
      (torusCentralizer (u ≫ B.j)).IsRepresentedBy B.j := by
  have := B.cover.isConnectedReductive.smooth
  have := B.cover.isConnectedReductive.isAffineHom
  have := B.cover.isConnectedReductive.connectedSpace
  obtain ⟨ν, hν⟩ := B.split.1.exists_cocharacter_centralizer_eq B.a
  obtain ⟨u, hu, -⟩ := CoverPreimage.exists_preimage_cocharacter B.cover _
    (hν.symm ▸ B.levi) B.square.represents
  exact ⟨u, by rw [torusCentralizer_gm_eq_dynamicCentralizer]; exact hu⟩

theorem closed_preimage : IsClosedSubgroup B.j := by
  obtain ⟨u, hu⟩ := B.preimage_direction
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  have := hC.smooth
  exact isSplitTorus_gm.isClosedSubgroup_torusCentralizer _ hu

theorem finite_projection : IsFinite B.f.hom.hom.left := by
  have := B.cover.isConnectedReductive.smooth
  have := B.cover.isConnectedReductive.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := B.split.1.isClosedSubgroup_torusCentralizer _ B.levi
  have : IsClosedImmersion B.j.hom.hom.left := B.closed_preimage
  have : IsClosedImmersion B.d.hom.hom.left := B.cover.isDerivedSubgroup.1
  have := B.cover.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have h : B.j.hom.hom.left ≫ B.π.hom.hom.left ≫ B.d.hom.hom.left =
      B.f.hom.hom.left ≫ i.hom.hom.left := congrArg (fun f => f.hom.hom.left) B.square.commutes
  have : IsFinite (B.f.hom.hom.left ≫ i.hom.hom.left) := by rw [← h]; infer_instance
  exact IsFinite.of_comp _ i.hom.hom.left

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {M : LocalFieldIntegralModel F G} {t : T.toGrp ⟶ H}

/-- An integral model upstairs, the inverse image level, and a chamber
whose torus projects into the prescribed torus of the smaller Levi. -/
structure Chamber (M : LocalFieldIntegralModel F G) (t : T.toGrp ⟶ H) where
  S : LocalFieldIntegralModel F B.C
  red : IsReductive S.group
  hom : S.Hom M (B.π ≫ B.d)
  level : M.integralPoints.comap (rationalPoints.map (B.π ≫ B.d)) = S.integralPoints
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  z : Z.toGrp ⟶ B.P
  maximal : IsMaximallySplitMaximalTorus (z ≫ B.j)
  Q : LocalFieldIntegralModel F Z.toGrp
  pinning : IntegralLeviChamber S Q B.j z
  g : Z.toGrp ⟶ T.toGrp
  square : z ≫ B.f = g ≫ t

theorem exists_chamber (hM : IsReductive M.group) (ht : IsMaximallySplitMaximalTorus (t ≫ i))
    (Q : LocalFieldIntegralModel F T.toGrp) (hQ : IsReductive Q.group)
    (h : Nonempty (Q.Hom M (t ≫ i))) : Nonempty (B.Chamber M t) := by
  obtain ⟨S, hS, ⟨φ⟩, hlev, Z, a, g, ha, hg, N, hN, ⟨b⟩⟩ :=
    simplyConnectedCoverModel M hM (t ≫ i) ht.1 Q hQ h B.d B.π B.cover
  have hmax := B.maximal_cover ht ha g hg
  have hle : SubgroupFunctor.range a ≤ (SubgroupFunctor.range i).comap (B.π ≫ B.d) := by
    rw [← SubgroupFunctor.range_comp_le_iff, hg, ← Category.assoc]
    exact SubgroupFunctor.range_comp_le _ _
  obtain ⟨z, rfl⟩ := B.square.represents.exists_comp_eq a hle
  obtain ⟨u, hu⟩ := B.preimage_direction
  obtain ⟨C⟩ := IntegralLeviChamber.exists_chamber hS hN b hmax isSplitTorus_gm hu
  refine ⟨S, hS, φ, hlev, Z, z, hmax, N, C, g, B.levi.hom_ext ?_⟩
  rw [Category.assoc, B.square.commutes] at hg
  rw [Category.assoc, Category.assoc, hg]

namespace Chamber
variable {B} (C : B.Chamber M t)

abbrev upper := C.pinning.lower

theorem upper_chamber : C.upper.RationalChamber := C.pinning.chamber

theorem upper_unramified : C.upper.UnramifiedTorus := C.pinning.unramified

variable [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {N : LocalFieldIntegralModel F G} {Q : LocalFieldIntegralModel F T.toGrp}
  (D : IntegralLeviChamber N Q i t)

def torusMap : C.upper.pin.torus ⟶ D.lower.pin.torus :=
  C.pinning.e.inv ≫ Additive.ofMul C.g ≫ D.e.hom

theorem projects : C.upper.pin.inclusion ≫ B.f =
    CommGroupScheme.groupHom (C.torusMap D) ≫ D.lower.pin.inclusion := by
  change C.pinning.lower.pin.inclusion ≫ B.f =
    (CommGroupScheme.groupHom C.pinning.e.inv ≫ C.g ≫ CommGroupScheme.groupHom D.e.hom) ≫
      D.pin.inclusion
  rw [C.pinning.inverse, Category.assoc, C.square, Category.assoc, Category.assoc, D.square]

theorem ambient : IsAmbientLeviCover (p := C.upper) (n := D.lower) B.f :=
  ⟨G, B.D, B.C, B.d, B.π, B.A, B.a, i, B.j, B.cover, B.split, B.levi, B.closed_preimage,
    B.square.commutes, B.square.represents.2⟩

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

def push : C.upper.datum.Y →ₗ[ℤ] D.lower.datum.Y :=
  RealTorusSpace.cocharacterMapInt ((𝕋).map (C.torusMap D))

theorem geometric : C.upper.pin.toSplitPinning.inclusion ≫ (𝔹).map B.f =
    CommGroupScheme.groupHom ((𝕋).map (C.torusMap D)) ≫ D.lower.pin.toSplitPinning.inclusion := by
  have h := congrArg (𝔹).map (C.projects D)
  rw [Functor.map_comp, Functor.map_comp] at h
  exact h

theorem leviTorus : IsLeviTorusMap (p := C.upper) (n := D.lower) B.f (C.push D) := by
  intro y
  rw [C.geometric D]
  exact (Category.assoc (CommGroupScheme.groupHom y)
    (CommGroupScheme.groupHom ((𝕋).map (C.torusMap D))) D.lower.pin.toSplitPinning.inclusion).symm

theorem injective : Function.Injective (C.push D) := by
  have := B.finite_projection
  have : IsFinite ((𝔹).map B.f).hom.hom.left :=
    MorphismProperty.of_isPullback
      (baseChange_map_isPullback (algebraBaseMap F Ω) B.f).flip inferInstance
  have := isFinite_torusRestriction C.upper.pin.isMaximalTorus.2.1
    D.lower.pin.isMaximalTorus.2.1 ((𝔹).map B.f) ((𝕋).map (C.torusMap D)) (C.geometric D)
  exact cocharacterMapInt_injective_of_isFinite _

theorem star (σ : Ω ≃ₐ[F] Ω) (y : C.upper.datum.Y) :
    (pinningStar D.lower.pin σ).val.coweightEquiv (C.push D y) =
      C.push D ((pinningStar C.upper.pin σ).val.coweightEquiv y) := by
  rw [← D.chamber, ← C.upper_chamber]
  exact cocharacterLattice.galoisRepresentation_postcompose F Ω (C.torusMap D) σ⁻¹ y

variable (L : IntegralLeviChamber M Q i t)

/-- The map of generic Levi groups extends across the two closed
centralizers in the ambient models. -/
theorem extends_projection : Nonempty (C.pinning.model.Hom L.model B.f) := by
  obtain ⟨a, ha⟩ := L.levi.2.1
  obtain ⟨b, -⟩ := C.pinning.levi.2.1
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  apply CentralizerModelReduction.exists_hom_of_isClosedImmersion a B.f
  rw [← B.square.commutes]
  exact b.comp C.hom

theorem level_preimage :
    L.model.integralPoints.comap (rationalPoints.map B.f) = C.pinning.model.integralPoints := by
  have hl : L.model.integralPoints = M.integralPoints.comap (rationalPoints.map i) :=
    L.levi.2.2.1
  have hc : C.pinning.model.integralPoints = C.S.integralPoints.comap (rationalPoints.map B.j) :=
    C.pinning.levi.2.2.1
  rw [hl, hc, ← C.level]
  ext x
  simp only [Subgroup.mem_comap, ← rationalPoints.map_comp_apply, B.square.commutes]

end Chamber

end FrameLeviCover
end Langlands.Endoscopy.Weighted
