import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanBorelCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped ENNReal
open Langlands.Global

/-- In a product chart, separate left translations in the first coordinate
and along its fibres suffice for left invariance of the product measure. -/
theorem isHaarMeasure_of_fibre_translations {X Y G : Type*}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
    [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology Y] [T2Space G]
    (μ : Measure X) (ν : Measure Y) [IsHaarMeasure μ] [IsHaarMeasure ν] [SFinite μ] [SFinite ν]
    (e : X × Y ≃ₜ G) (he : ∀ g : G, ∃ u : X, ∀ x : X, ∃ v : Y,
      ∀ y : Y, g * e (x,y) = e (u * x,v * y)) :
    IsHaarMeasure ((μ.prod ν).map e) where
  lt_top_of_isCompact K hK := by
    rw [Measure.map_apply e.continuous.measurable hK.measurableSet]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
  map_mul_left_eq_self g := by
    obtain ⟨u,hu⟩ := he g
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have hm := e.continuous.measurable
    have hg := (continuous_const_mul g).measurable
    have hfg : Measurable (fun x => f (g * x)) := hf.comp hg
    have hfge : Measurable (fun p => f (g * e p)) := hfg.comp hm
    have hfe : Measurable (fun p => f (e p)) := hf.comp hm
    rw [lintegral_map hf hg,lintegral_map hfg hm,lintegral_map hf hm,
      lintegral_prod _ hfge.aemeasurable,
      lintegral_prod _ hfe.aemeasurable]
    refine Eq.trans ?_ (lintegral_mul_left_eq_self (μ := μ)
      (fun x => ∫⁻ y, f (e (x,y)) ∂ν) u)
    refine lintegral_congr fun x => ?_
    obtain ⟨v,hv⟩ := hu x
    simp only [hv]
    exact lintegral_mul_left_eq_self (μ := ν) (fun y => f (e (u*x,y))) v

variable (F : Type) [Field F] [NumberField F]
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => jordanCentralizer F
local notation "B" => jordanBorel F
local notation "a" => jordanSection F

variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [MeasurableSpace (Ideles F)]

/-- The left Borel measure in ratio and centralizer coordinates, with section on the left. -/
def jordanBorelHaar (μI : Measure (Ideles F)) (μZ : Measure (↥Z)) : Measure (↥B) :=
  (μI.prod μZ).map (jordanBorelChart F)

theorem jordanBorelHaar_isHaarMeasure [BorelSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (Ideles F)]
    [SecondCountableTopology (AdelicGL.determinantNormOne F 2)] [T2Space (AdelicGL.determinantNormOne F 2)]
    (μI : Measure (Ideles F)) (μZ : Measure (↥Z)) [IsHaarMeasure μI] [IsHaarMeasure μZ]
    [SFinite μI] [SFinite μZ] : IsHaarMeasure (jordanBorelHaar F μI μZ) := by
  let : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set N)
  let : T2Space (B) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ B)).t2Space
  apply isHaarMeasure_of_fibre_translations μI μZ (jordanBorelChart F)
  intro g
  refine ⟨jordanRatio F g,fun t => ?_⟩
  let r := jordanRatio F g * t
  let c := (a r)⁻¹ * (g * a t)
  have hc : c.val ∈ Z := (jordanRatio_eq_one F c).mp (by
    unfold c r
    rw [map_mul,map_inv,jordanRatio_section,map_mul (jordanRatio F) g,jordanRatio_section,inv_mul_cancel])
  refine ⟨⟨_,hc⟩,fun z => Subtype.ext ?_⟩
  change g.val * ((a t).val * z.val) = (a r).val * (((a r).val⁻¹ * (g.val * (a t).val)) * z.val)
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel_left]

end Langlands.KazhdanPatterson.RankTwoMoments
