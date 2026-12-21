import Langlands.Endoscopy.GenericIntertwining.WallEntries
import Langlands.Geometry.Building.BruhatTitsAvailabilityProof
import Langlands.BruhatTits.SpecialCompact.CongruenceBasis.ModelCocharacter

/-! # A single special compact with integral charts and Weyl representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
open Langlands.Geometry.Building Langlands.BruhatTits.SpecialCompact
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl.CompactModel

universe u

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}

/-- Build the lift in the full model via its relative identity component.
The same integral split torus handles all cocharacters. -/
def liftOfTorus (C : CompactModel i) (D : RelativeComponentModelData ↥𝒪[k] k G)
    (he : D.full.integralPoints = C.K.toSubgroup) (T : IntegralTorusData D S i)
    (hs : IsSplitTorus T.torus.toGrp) : C.IntegralLift where
  M := D.full
  smooth := D.full_smooth
  torus := T.torus
  inclusion := T.inclusion ≫ D.inclusion.hom
  extendsOn := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨ν, hν, -⟩ := hs.existsUnique_baseChangeCocharacter (Spec.algebraMap ↥𝒪[k] k) T.torus
      (CommGroupScheme.groupHom y ≫ T.genericIso.inv)
    refine ⟨CommGroupScheme.groupHom ν, ?_⟩
    have hd := D.inclusion.generic_comm
    have ht := T.generic_comm
    unfold IntegralModel.genericCocharacter Dynamic.baseChangeCocharacter at *
    rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, hd,
      Category.comp_id, ht, ← Category.assoc, hν, Category.assoc, Iso.inv_hom_id_assoc]
  level := by
    intro χ _ x _
    rw [he]
    rfl

/-- At an apartment special vertex, keep the full integral model and the
integral torus giving the prescribed maximal split torus of the generic fibre. -/
private theorem nonempty_lift_at (hG : IsConnectedReductive G) (B : KPBuildingAssignment.{u})
    (hB : B.IsAvailableFor k G hG) (x : (B.datum k G hG).base.Apartment)
    (hx : (B.datum k G hG).base.apartment.IsSpecialApartmentVertex x)
    (C : CompactModel (B.datum k G hG).base.i)
    (he : C.K.toSubgroup = (B.datum k G hG).base.apartment.specialCompactSubgroup x) :
    Nonempty C.IntegralLift := by
  let V := (B.datum k G hG).base.toValuationBuildingData
  have hv : V.IsVertex (V.apartmentMap x) := ⟨1, x, one_smul _ _, hx.2⟩
  let Ω := V.vertexModelIndex (V.apartmentMap x) hv
  have hΩ : Ω.val = V.translatedApartmentMap 1 '' {x} := by
    rw [show Ω = V.vertexModelIndex (V.apartmentMap x) hv from rfl,
      ValuationBuildingData.coe_vertexModelIndex, Set.image_singleton,
      ValuationBuildingData.translatedApartmentMap_one]
  have hax := hB.bruhatTitsGroupSchemes
  let D := (B.datum k G hG).models.model Ω
  have hD : D.full.integralPoints = C.K.toSubgroup :=
    (V.integralPoints_vertexModelIndex _ hax.full_points _ hv).trans he.symm
  let T := (B.datum k G hG).models.torus Ω 1 {x} hΩ
  have ht : IsSplitTorus T.torus.toGrp := (hax.torus_clause Ω 1 {x} hΩ).1.1
  have h : ∃ T' : IntegralTorusData D (B.datum k G hG).base.S (B.datum k G hG).base.i,
      IsSplitTorus T'.torus.toGrp := by
    refine ⟨{ torus := T.torus, genericIso := T.genericIso, inclusion := T.inclusion,
              generic_comm := ?_ }, ht⟩
    simpa only [innerIso_one_hom, Category.comp_id] using T.generic_comm
  obtain ⟨T', ht'⟩ := h
  exact ⟨C.liftOfTorus D hD T' ht'⟩

omit [IsNonarchimedeanLocalField k] in
private theorem transfer_existence {S' : CommGroupScheme (Spec (CommRingCat.of k))}
    {i' : S'.toGrp ⟶ G} (hS : S' = S) (hi : HEq i' i)
    (h : ∃ C : CompactModel i', Nonempty C.IntegralLift) :
    ∃ C : CompactModel i, Nonempty C.IntegralLift := by
  subst hS
  obtain rfl := eq_of_heq hi
  exact h

/-- A common compact for all dynamic products, Weyl representatives and
integral wall charts exists at any prescribed maximal split torus. -/
theorem exists_integral (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    ∃ C : CompactModel i, Nonempty C.IntegralLift := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨B₀, hB₀⟩ := bruhatTitsAvailability.{u}
  obtain ⟨B, hB, hS, he⟩ := validAssignmentTorusRebasing B₀ hB₀ k G hG S i hi
  refine transfer_existence hS he ?_
  let V := (B.datum k G hG).base.toValuationBuildingData
  have hA : B.IsAvailableFor k G hG := hB.isAvailableFor
  obtain ⟨x, hx⟩ := availableSpecialVertexExistence k G hG B hA
  obtain ⟨v, hv⟩ := V.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter V.i
  obtain ⟨hp, _, _⟩ := availableSimultaneousStandardBasis k G hG B hB v hv x hx
  have hw := ((BruhatTits.Iwasawa.availableIwasawa k G hG B hA v hv).1 x hx).2.2.1
  let K : OpenSubgroup (rationalPoints G) := ⟨V.apartment.specialCompactSubgroup x, hp.2.1.2.1⟩
  let C : CompactModel V.i := ⟨K, hp.2.1.1,
    ⟨hG, V.isMaximalSplitTorus, hp.2.2.1, v, hv, hp.2.2.2⟩, hw.2.1⟩
  exact ⟨C, nonempty_lift_at hG B hA x hx C rfl⟩

/-- Choose the level and its integral lift together. -/
def withIntegral (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    Σ C : CompactModel i, C.IntegralLift :=
  ⟨(exists_integral hG hi).choose, Classical.choice (exists_integral hG hi).choose_spec⟩

end Langlands.Endoscopy.GenericIntertwining.RationalWeyl.CompactModel
