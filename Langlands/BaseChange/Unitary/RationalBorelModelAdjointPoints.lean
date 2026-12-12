import Langlands.BaseChange.Unitary.RationalBorelModelAdjointPair
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.Rational.CenterQuotientModel
import Langlands.GroupScheme.Rational.GeometricBorelOppositeCocharacter
import Langlands.GroupScheme.Rational.ParabolicOppositeRootModel

/-! # The rational point model of the adjoint Borel pair -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open Langlands.AlgebraicGeometry.PointTopology Langlands.ClosedSemidirect Langlands.GroupScheme
open scoped CategoryTheory.MonObj Pointwise ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} (D : M.IntegralAdjointPair)

local notation "η[" K "]" => fractionBaseMap K
local notation "F[" K "]" => GroupScheme.baseChange η[K]

abbrev genericGroup : FieldGroup k := F[k].obj D.group

abbrev genericBorel : FieldGroup k := F[k].obj D.extension.borel.group

abbrev genericTorus : FieldCommGroup k := (CommGroupScheme.baseChange η[k]).obj D.torus

abbrev genericBorelMap : D.genericBorel ⟶ D.genericGroup :=
  F[k].map D.extension.borel.inclusion

abbrev genericTorusToBorel : D.genericTorus.toGrp ⟶ D.genericBorel :=
  F[k].map D.extension.torus.inclusion

theorem genericReductive : IsConnectedReductive D.genericGroup :=
  D.isQuotient.isReductive_target.isConnectedReductive_baseChange η[k]

local instance genericAffineHom : IsAffineHom D.genericGroup.X.hom :=
  D.genericReductive.isAffineHom

local instance genericAffine : IsAffine D.genericGroup.X.left :=
  isAffine_of_isAffineHom D.genericGroup.X.hom

local instance genericSmooth : Smooth D.genericGroup.X.hom :=
  D.genericReductive.smooth

local instance integralAffineHom : IsAffineHom D.group.X.hom :=
  D.isQuotient.isReductive_target.isAffineHom

local instance integralSmooth : Smooth D.group.X.hom :=
  D.isQuotient.isReductive_target.smooth

theorem genericBorelPair : IsGeometricBorelSubgroup D.genericBorelMap ∧
    IsMaximalTorus (T := D.genericTorus) (D.genericTorusToBorel ≫ D.genericBorelMap) := by
  refine ⟨D.borelFieldPoint η[k], ?_⟩
  rw [← F[k].map_comp]
  exact D.maximalTorus.fieldPoint η[k]

theorem genericBorelAffine : IsAffineHom D.genericBorel.X.hom :=
  D.genericBorelPair.1.1.isClosedSubgroup.isAffineHom

/-- A cocharacter of the maximal torus displaying the Borel and its opposite. -/
structure OppositeDirection where
  direction : cocharacterLattice D.genericTorus
  borel : (Dynamic.parabolic (CommGroupScheme.groupHom direction ≫
    D.genericTorusToBorel ≫ D.genericBorelMap)).IsRepresentedBy D.genericBorelMap
  centralizer : Dynamic.centralizer (CommGroupScheme.groupHom direction ≫
    D.genericTorusToBorel ≫ D.genericBorelMap) =
      SubgroupFunctor.range (D.genericTorusToBorel ≫ D.genericBorelMap)
  opposite : IsGeometricBorelSubgroup (Dynamic.Affine.parabolicHom
    (CommGroupScheme.groupHom (-direction) ≫ D.genericTorusToBorel ≫ D.genericBorelMap))

def oppositeDirection : D.OppositeDirection := Classical.choice (show Nonempty D.OppositeDirection
    from by
  obtain ⟨ν, hB, hT, hO⟩ := D.genericBorelPair.1.exists_oppositeDynamicBorel
    D.genericReductive D.genericBorelPair.2 D.genericTorusToBorel rfl
  exact ⟨⟨ν, hB, hT, hO⟩⟩)

namespace OppositeDirection

variable {D} (C : D.OppositeDirection)

/-- The opposite cocharacter in the same ambient maximal torus. -/
abbrev oppositeCocharacter : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ D.genericGroup :=
  CommGroupScheme.groupHom (-C.direction) ≫ D.genericTorusToBorel ≫ D.genericBorelMap

abbrev oppositeBorel : FieldGroup k := Dynamic.Affine.parabolicScheme C.oppositeCocharacter

abbrev oppositeMap : C.oppositeBorel ⟶ D.genericGroup :=
  Dynamic.Affine.parabolicHom C.oppositeCocharacter

abbrev oppositeRadical : FieldGroup k := Dynamic.Affine.unipotentScheme C.oppositeCocharacter

theorem oppositeCentralizer :
    (Dynamic.centralizer C.oppositeCocharacter).IsRepresentedBy
      (D.genericTorusToBorel ≫ D.genericBorelMap) := by
  refine ⟨D.genericBorelPair.2.2.1.mono_overHom, ?_⟩
  rw [oppositeCocharacter, groupHom_neg_comp_eq_oppositeCocharacter,
    Dynamic.centralizer_oppositeCocharacter]
  exact C.centralizer.symm

def torusToOpposite : D.genericTorus.toGrp ⟶ C.oppositeBorel :=
  Dynamic.centralizerToParabolic (Dynamic.Affine.isRepresentedBy_parabolicHom _) C.oppositeCentralizer

theorem torusToOpposite_comp :
    C.torusToOpposite ≫ C.oppositeMap = D.genericTorusToBorel ≫ D.genericBorelMap :=
  Dynamic.centralizerToParabolic_comp _ _

def oppositeRadicalMap : C.oppositeRadical ⟶ C.oppositeBorel :=
  Dynamic.unipotentToParabolic (Dynamic.Affine.isRepresentedBy_parabolicHom _)
    (Dynamic.Affine.isRepresentedBy_unipotentHom _)

theorem oppositeRadicalMap_comp :
    C.oppositeRadicalMap ≫ C.oppositeMap = Dynamic.Affine.unipotentHom C.oppositeCocharacter :=
  Dynamic.unipotentToParabolic_comp _ _

theorem oppositeAffine : IsAffineHom C.oppositeBorel.X.hom :=
  C.opposite.1.isClosedSubgroup.isAffineHom

theorem isOppositeRadical : LeviSubgroup.IsGeometricUnipotentRadical C.oppositeRadicalMap := by
  let := C.oppositeAffine
  have hr : (Dynamic.unipotent C.oppositeCocharacter).IsRepresentedBy
      (C.oppositeRadicalMap ≫ C.oppositeMap) := by
    rw [C.oppositeRadicalMap_comp]
    exact Dynamic.Affine.isRepresentedBy_unipotentHom _
  exact (Dynamic.isGeometricUnipotentRadical_of_centralizer C.oppositeCocharacter
    _ _ _ (Dynamic.Affine.isRepresentedBy_parabolicHom _) hr C.oppositeCentralizer
    (D.isTorus.baseChange η[k]).isConnectedReductive).leviSubgroup_of_unipotentFieldExtension
    unipotentFieldExtensionStatement

end OppositeDirection

abbrev Points := rationalPoints D.genericGroup

abbrev pointTopology : TopologicalSpace D.Points :=
  rationalPointTopology k D.genericGroup.X

theorem pointIsTopologicalGroup : @IsTopologicalGroup D.Points D.pointTopology _ :=
  rationalPoint_isTopologicalGroup k D.genericGroup

theorem pointLocallyCompact : @LocallyCompactSpace D.Points D.pointTopology :=
  rationalPoint_locallyCompactSpace k D.genericGroup

private theorem closedPointRange {H : FieldGroup k} (i : H ⟶ D.genericGroup)
    (hi : IsClosedSubgroup i) :
    letI := D.pointTopology
    IsClosed ((rationalPoints.map i).range : Set D.Points) := by
  let := D.pointTopology
  let : IsClosedImmersion i.hom.hom.left := hi
  let : IsAffine H.X.left := isAffine_of_isAffineHom i.hom.hom.left
  let : TopologicalSpace (rationalPoints H) := rationalPointTopology k H.X
  exact (isClosedEmbedding_rationalPointMap k i.hom.hom).isClosed_range

private theorem pointBorelTriple_normalizes
    (t : rationalPoints D.genericTorus.toGrp →* rationalPoints D.genericBorel)
    (r : rationalPoints D.genericRadical →* rationalPoints D.genericBorel)
    (q : rationalPoints D.genericBorel →* rationalPoints D.genericTorus.toGrp)
    (hker : q.ker = r.range)
    (f : rationalPoints D.genericBorel →* D.Points) :
    (f.comp t).range ≤ Subgroup.normalizer ((f.comp r).range : Set D.Points) := by
  have hnorm (m : rationalPoints D.genericBorel) (u : D.Points)
      (hu : u ∈ (f.comp r).range) : f m * u * (f m)⁻¹ ∈ (f.comp r).range := by
    obtain ⟨x, rfl⟩ := hu
    have hx : q (r x) = 1 := by
      change r x ∈ q.ker
      rw [hker]
      exact ⟨x, rfl⟩
    have hy : m * r x * m⁻¹ ∈ r.range := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_mul, hx, mul_one, map_inv, mul_inv_cancel]
    obtain ⟨y, hy⟩ := hy
    exact ⟨y, by simpa only [MonoidHom.comp_apply, map_mul, map_inv] using congrArg f hy⟩
  rintro _ ⟨z, rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  change u ∈ (f.comp r).range ↔ f (t z) * u * (f (t z))⁻¹ ∈ (f.comp r).range
  exact ⟨hnorm (t z) u, fun hu => by simpa [mul_assoc] using hnorm (t z)⁻¹ _ hu⟩

/-- The point Borel uses the actual torus, radical and Borel images. -/
def pointBorelTriple : @Triple D.Points _ D.pointTopology := by
  letI := D.pointTopology
  let t := rationalPoints.map D.genericTorusToBorel
  let r : rationalPoints D.genericRadical →* rationalPoints D.genericBorel :=
    rationalPoints.map D.genericRadicalInclusion
  let q : rationalPoints D.genericBorel →* rationalPoints D.genericTorus.toGrp :=
    rationalPoints.map (F[k].map D.extension.projection)
  let f := rationalPoints.map D.genericBorelMap
  have ht (x : rationalPoints D.genericTorus.toGrp) : q (t x) = x := by
    change (x ≫ (F[k].map D.extension.torus.inclusion).hom.hom) ≫
      (F[k].map D.extension.projection).hom.hom = x
    rw [Category.assoc, ← Grp.comp_hom_hom, ← F[k].map_comp, D.extension.section_eq,
      F[k].map_id, Grp.id_hom_hom]
    exact Category.comp_id x
  have hker : q.ker = r.range := by
    apply rationalPoints_ker_eq_range_of_fppfQuotient
    rw [SubgroupFunctor.range_baseChangeHom]
    exact D.extension.isFppfQuotient.baseChange η[k]
  have hf : Function.Injective f := by
    let : Mono D.genericBorelMap.hom.hom := D.genericBorelPair.1.1.isClosedSubgroup.mono_overHom
    intro x y he
    exact (cancel_mono D.genericBorelMap.hom.hom).mp he
  refine
    { M := (rationalPoints.map (D.genericTorusToBorel ≫ D.genericBorelMap)).range
      U := (rationalPoints.map (D.genericRadicalInclusion ≫ D.genericBorelMap)).range
      P := f.range
      closed_M := D.closedPointRange _ D.genericBorelPair.2.2.1
      closed_U := D.closedPointRange _
        (D.isGenericRadical.1.isClosedSubgroup.comp D.genericBorelPair.1.1.isClosedSubgroup)
      closed_P := D.closedPointRange _ D.genericBorelPair.1.1.isClosedSubgroup
      normalizes := ?_
      intersection := ?_
      product_eq := ?_ }
  · change (f.comp t).range ≤ Subgroup.normalizer ((f.comp r).range : Set D.Points)
    exact D.pointBorelTriple_normalizes t r q hker f
  · change (f.comp t).range ⊓ (f.comp r).range = ⊥
    refine le_antisymm (fun x hx => ?_) bot_le
    obtain ⟨⟨m, hm⟩, ⟨v, hv⟩⟩ := hx
    have he := hf (hm.trans hv.symm)
    have hq : q (r v) = 1 := by
      change r v ∈ q.ker
      rw [hker]
      exact ⟨v, rfl⟩
    have hm' : m = 1 := (ht m).symm.trans ((congrArg q he).trans hq)
    exact Subgroup.mem_bot.mpr (by simpa [hm'] using hm.symm)
  · change (f.range : Set D.Points) = ((f.comp t).range : Set D.Points) *
      ((f.comp r).range : Set D.Points)
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      have h : (t (q p))⁻¹ * p ∈ r.range := by
        rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, ht, inv_mul_cancel]
      obtain ⟨v, hv⟩ := h
      refine ⟨f (t (q p)), ⟨_, rfl⟩, f (r v), ⟨_, rfl⟩, ?_⟩
      change f (t (q p)) * f (r v) = f p
      rw [hv, ← map_mul, mul_inv_cancel_left]
    · rintro ⟨_, ⟨m, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
      exact ⟨t m * r v, f.map_mul _ _⟩

/-- The compact open level and opposite radical are the actual point images. -/
def pointBorel (C : D.OppositeDirection) : @BorelData D.Points _ D.pointTopology := by
  letI := D.pointTopology
  exact
    { borel := D.pointBorelTriple
      level :=
        { openSubgroup := ⟨D.model.integralPoints, D.model.isOpen_integralPoints_localField⟩
          isCompact := D.model.isCompact_integralPoints_localField }
      opposite := (rationalPoints.map (C.oppositeRadicalMap ≫ C.oppositeMap)).range
      closed_opposite := D.closedPointRange _
        (C.isOppositeRadical.1.isClosedSubgroup.comp C.opposite.1.isClosedSubgroup) }

/-- The Borel model formed by the integral adjoint pair and its rational point images. -/
def rationalModel (C : D.OppositeDirection) :
    letI := D.pointTopology
    RationalBorelModel k (D.pointBorel C) := by
  letI := D.pointTopology
  let : Smooth D.extension.borel.group.X.hom := D.borelSmooth
  exact
    { group := D.genericGroup
      reductive := D.genericReductive
      model := D.model
      model_reductive := D.isQuotient.isReductive_target
      points := MulEquiv.refl _
      topology := (Homeomorph.refl D.Points).isHomeomorph
      level_eq := Subgroup.map_id _
      torus := D.genericTorus
      borel := D.genericBorel
      torusToBorel := D.genericTorusToBorel
      borelMap := D.genericBorelMap
      isBorelPair := D.genericBorelPair
      integralBorel :=
        { group := D.extension.borel.group
          affine := D.borelAffine
          genericIso := Iso.refl _ }
      integralBorelMap :=
        { hom := D.extension.borel.inclusion
          generic_comm := by
            change D.genericBorelMap ≫ 𝟙 _ = 𝟙 _ ≫ D.genericBorelMap
            simp }
      integralBorel_closed := D.extension.borel.closed
      integralTorus := D.torus
      integralTorus_isTorus := D.isTorus
      integralTorusToBorel := D.extension.torus.inclusion
      integralTorus_closed := D.extension.torus.closed.comp D.extension.borel.closed
      integralTorusGenericIso := Iso.refl _
      integralTorus_generic := by
        change D.genericTorusToBorel ≫ 𝟙 _ = 𝟙 _ ≫ D.genericTorusToBorel
        simp
      specialFibre_borelPair := by
        let b := IntegralModel.residueBaseMap ↥𝒪[k]
        exact ⟨D.borelFieldPoint b, D.maximalTorus.fieldPoint b⟩
      borel_affine := D.genericBorelAffine
      radical := D.genericRadical
      radicalMap := D.genericRadicalInclusion
      isRadical := D.isGenericRadical
      torus_eq := Subgroup.map_id _
      borel_eq := Subgroup.map_id _
      radical_eq := Subgroup.map_id _ }

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
