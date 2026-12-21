import Langlands.Endoscopy.CoTempered.ComponentTransferStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedInducedTrace
import Langlands.Representation.Compact.AdmissibleFiniteMultiplicityProof
import Langlands.Representation.Filtration.CoarseJacquetFactorization

/-! # Analytic temperedness on an open subgroup with compatible center -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.CoTempered

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Subgroup G}

namespace ComponentFunctors

/-- The central quotient map induced by the subgroup inclusion. -/
def quotientInclusion (hz : Subgroup.center H ≤ (Subgroup.center G).comap H.subtype) :
    (H ⧸ Subgroup.center H) →* (G ⧸ Subgroup.center G) :=
  QuotientGroup.map _ _ H.subtype hz

theorem quotientInclusion_open [IsTopologicalGroup G] (ho : IsOpen (H : Set G))
    (hz : Subgroup.center H ≤ (Subgroup.center G).comap H.subtype) :
    Topology.IsOpenEmbedding (quotientInclusion hz) := by
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · apply (QuotientGroup.isQuotientMap_mk (Subgroup.center H)).continuous_iff.mpr
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val
  · intro x y
    induction x using Quotient.inductionOn with
    | h x =>
      induction y using Quotient.inductionOn with
      | h y =>
        change QuotientGroup.mk (x : G) = (QuotientGroup.mk (y : G) : G ⧸ Subgroup.center G) → _
        intro h
        have hh : (x : G)⁻¹ * (y : G) ∈ Subgroup.center G := QuotientGroup.eq.mp h
        apply QuotientGroup.eq.mpr
        apply Subgroup.comap_center_le_center H.subtype_injective
        exact hh
  · apply (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center H)).isOpenMap_iff.mpr
    exact QuotientGroup.isOpenMap_coe.comp ho.isOpenEmbedding_subtypeVal.isOpenMap

/-- An open subgroup gives the same smoothness condition on algebraic functionals. -/
def liftFunctional (ho : IsOpen (H : Set G)) (π : SmoothRep.{0,u,v} ℂ G)
    (ℓ : SmoothDual (SmoothRep.restrictSubgroup H π).representation) :
    SmoothDual π.representation := by
  refine ⟨ℓ.val, ?_⟩
  obtain ⟨K, hK⟩ := ℓ.property
  refine ⟨⟨K.toSubgroup.map H.subtype, ho.isOpenEmbedding_subtypeVal.isOpenMap _ K.isOpen⟩, ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨h, hh, rfl⟩ := hg
  exact hK ⟨h, hh⟩

/-- Restrict a unitary central character when the subgroup center consists
of elements central in the ambient group. -/
def centralCharacter (hz : Subgroup.center H ≤ (Subgroup.center G).comap H.subtype)
    {π : SmoothRep.{0,u,v} ℂ G} (c : UnitaryCentralCharacter π.representation) :
    UnitaryCentralCharacter (SmoothRep.restrictSubgroup H π).representation where
  character := c.character.comp ((H.subtype.comp (Subgroup.center H).subtype).codRestrict
    (Subgroup.center G) (fun z => hz z.property))
  isOpen_ker := by
    have hc : Continuous (fun z : Subgroup.center H =>
        (⟨z.val, hz z.property⟩ : Subgroup.center G)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact c.isOpen_ker.preimage hc
  norm_eq_one z := c.norm_eq_one ⟨z.val, hz z.property⟩
  acts z v := c.acts ⟨z.val, hz z.property⟩ v

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology (H ⧸ Subgroup.center H)]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]

theorem tempered (ho : IsOpen (H : Set G))
    (hz : Subgroup.center H ≤ (Subgroup.center G).comap H.subtype)
    (π : SmoothRep.{0,u,v} ℂ G)
    {μ : Measure (G ⧸ Subgroup.center G)} [μ.IsHaarMeasure]
    (ht : IsTemperedModCenter π.representation μ)
    (ν : Measure (H ⧸ Subgroup.center H)) [ν.IsHaarMeasure] :
    IsTemperedModCenter (SmoothRep.restrictSubgroup H π).representation ν := by
  let : LocallyCompactSpace H := ho.locallyCompactSpace
  have he := quotientInclusion_open ho hz
  let := Measure.IsHaarMeasure.comap (mH := inferInstance) μ he
  apply (isTemperedModCenter_iff_haar _ (μ.comap (quotientInclusion hz)) ν).mp
  obtain ⟨ha, c, hc⟩ := ht
  refine ⟨Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup π ha ⟨H, ho⟩,
    centralCharacter hz c, ?_⟩
  intro ℓ v ε hε
  have heq : (centralCharacter hz c).coefficientNorm ℓ v =
      c.coefficientNorm (liftFunctional ho π ℓ) v ∘ quotientInclusion hz := by
    funext x
    induction x using Quotient.inductionOn with
    | h x => rfl
  rw [heq]
  apply MemLp.comp_of_map _ he.continuous.measurable.aemeasurable
  rw [he.measurableEmbedding.map_comap]
  exact (hc (liftFunctional ho π ℓ) v ε hε).restrict _

end ComponentFunctors

open Aubert.General.RepresentedParabolic

/-- The connected analytic criterion suffices once the two centers are
compatible. This works for every simple subquotient of the restriction. -/
theorem RationalRealization.temperedRestriction_of_analytic
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology (H ⧸ Subgroup.center H)]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    [MeasurableSpace (H ⧸ Subgroup.center H)] [BorelSpace (H ⧸ Subgroup.center H)]
    (D : RationalRealization F H) (ho : IsOpen (H : Set G))
    (hz : Subgroup.center H ≤ (Subgroup.center G).comap H.subtype)
    {μ : Measure (G ⧸ Subgroup.center G)} [μ.IsHaarMeasure]
    (ν : Measure (H ⧸ Subgroup.center H)) [ν.IsHaarMeasure]
    (hconn : letI : T2Space F := BruhatTits.localField_t2Space F
             ∀ X : SmoothRep.{0,u,v} ℂ H, X.IsIrreducible →
               IsTemperedModCenter X.representation ν →
                 IsNormalizedExponentTempered D.chart.reductive (D.rep X))
    (π : SmoothRep.{0,u,v} ℂ G) (ht : IsTemperedModCenter π.representation μ) :
    D.TemperedRestriction π := by
  let : LocallyCompactSpace H := ho.locallyCompactSpace
  have htH := ComponentFunctors.tempered ho hz π ht ν
  intro X hi hx
  exact hconn X hi (IsTemperedModCenter.of_isSubquotient htH hx
    (SmoothRep.isAdmissible_of_subquotient_of_compactOpenCofinal
      Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal htH.1 hx))

end Langlands.Endoscopy.CoTempered
