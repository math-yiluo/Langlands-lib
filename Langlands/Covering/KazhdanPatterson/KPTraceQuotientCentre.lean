import Langlands.Covering.KazhdanPatterson.KPTraceCommonTensor
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowerMeasure

/-! # Central measures after splitting off the positive real factor -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 350000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private closed_centre_set from Langlands.Covering.KazhdanPatterson.KPTraceCentrePowerProper
open _root_.Topology
open scoped NNReal

private theorem split_measure_identity {X Y : Type} [Group X] [TopologicalSpace X]
    [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (ν : Measure X) [SFinite ν] (ρ : Measure Y) [SFinite ρ]
    (π : Y → X) (hp : Measurable π) (j : ℕ) (hj : 0 < j)
    (h : ρ.map π = (j : ℝ≥0)⁻¹ • ν.map (fun x => x ^ j)) :
    (α.prod ν).map (Prod.map (fun t => t ^ j) (fun x => x ^ j)) =
      (α.prod ρ).map (Prod.map id π) := by
  rw [← Measure.map_prod_map _ _ (continuous_pow j).measurable (continuous_pow j).measurable,
    ← Measure.map_prod_map _ _ measurable_id hp,Measure.map_id,h,kpTrace_positive_map_pow α j hj,
    Measure.prod_smul_left,Measure.prod_smul_right]

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "D" => C.datum
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
set_option maxRecDepth 8192
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "G" => AdelicGL K (r+1)
local notation "E" => (D).cocycle.Extension
local notation "q₀" => n / kpCenterDegree (r+1) n c
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
local notation "π₀" => kpNumberFieldAdelicProjection D
local notation "X" => Subgroup.center H
local notation "Y" => Subgroup.center M

/-- Projection on centres after removing the split factor. -/
def quotientCentreProjection : Y →* X :=
  ((P).comp (Subgroup.center M).subtype).codRestrict X fun z => by
    let := C.topology
    let := C.group
    let := (D).adelicTopology
    have h := kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj (Nat.succ_ne_zero r)
    exact Subgroup.map_center_le_center h.surjective ⟨_,z.property,rfl⟩

theorem proper_quotientCentreProjection :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    IsProperMap C.quotientCentreProjection := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpSplitCentreQuotient_t2Space D C.levels C.proj (Nat.succ_ne_zero r)
    (fun a => Subtype.ext a.property)
  have hp := isProperMap_kpSplitCentreQuotientProjection D C.levels C.proj (Nat.succ_ne_zero r)
    (fun a => Subtype.ext a.property)
  exact isProperMap_of_comp_of_inj ((hp.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hp.comp closed_centre_set.isClosedEmbedding_subtypeVal.isProperMap)
    Subtype.val_injective

variable (r) in
/-- Powering is proper on the centre of the norm-one group. -/
theorem proper_normOneCentre_pow [IsTotallyComplex K] (j : ℕ) (hj : 0 < j) :
    IsProperMap (fun x : X => x ^ j) := by
  obtain ⟨ht,hl,-,-⟩ := kpTrace_adelic_topology K (r+1)
  let f : X → ℝ≥0ˣ × X := fun x => (1,x)
  have hf : IsProperMap f := by
    refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkRight 1, ?_⟩
    have : Set.range f = ({1} ×ˢ Set.univ) := by simp [f, Set.singleton_prod]
    rw [this]
    exact isClosed_singleton.prod isClosed_univ
  let i := (kpTraceSplitCentreEquiv e).toMonoidHom.comp (MonoidHom.inr ℝ≥0ˣ X)
  have hi : IsProperMap i := (kpTraceSplitCentreEquiv e).toHomeomorph.isProperMap.comp hf
  apply isProperMap_of_comp_of_inj (continuous_pow j) hi.continuous _
    ((kpTraceSplitCentreEquiv e).injective.comp (show Function.Injective f from
      fun _ _ h => congrArg Prod.snd h))
  have he : i ∘ (fun x : X => x ^ j) = (fun z : Subgroup.center G => z ^ j) ∘ i :=
    funext fun _ => map_pow i _ _
  rw [he]
  exact (kpTraceCentrePowerProper K r j hj).comp hi

theorem split_projection_apply :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ y : E, (e) ((π₀) y) = ((d y).1, (P) (d y).2) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro y
  rw [kpTraceCoverSplit_apply]
  rfl

/-- The projected Haar identity on quotient centres includes the Jacobian of
the power map on the split factor. -/
def ProjectedQuotientCentres [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) (ρ : Measure Y) : Prop :=
  ρ.map C.quotientCentreProjection = (((q₀) : ℕ) : ℝ≥0)⁻¹ • ν.map (fun z => z ^ (q₀))

/-- Restoring the positive real factor absorbs the inverse power-degree scalar. -/
def ProjectedSplitCentresStatement : Prop :=
  ∀ [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (ν : Measure X) [SFinite ν] (ρ : Measure Y) [SFinite ρ],
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace Y], C.ProjectedQuotientCentres ν ρ → C.ProjectedSplitCentres α ν ρ

theorem projectedSplitCentres : C.ProjectedSplitCentresStatement := by
  intro _ _ _ α _ ν _ ρ _
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center G) := borel _
  let : BorelSpace (Subgroup.center G) := ⟨rfl⟩
  let : MeasurableSpace Z := borel _
  let : BorelSpace Z := ⟨rfl⟩
  obtain ⟨_,_,_,_,_,_,_,hsc,_,_,_,_,_,_,_,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  intro _ h f hf
  have hj : 0 < (q₀) := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := Nat.mul_div_cancel' (kpCenterDegree_dvd (r+1) n c)
    rw [hz,mul_zero] at he
    exact NeZero.ne n he.symm
  have hp := C.proper_quotientCentreProjection.continuous
  unfold ProjectedQuotientCentres at h
  have hmap := split_measure_identity α ν ρ C.quotientCentreProjection hp.measurable (q₀) hj h
  have hπ := kpNumberFieldAdelicProjection_continuous D C.levels C.proj
  have hL : Continuous (fun z : Subgroup.center G => f (z.val ^ (q₀))) :=
    hf.comp ((continuous_pow _).comp continuous_subtype_val)
  have hR : Continuous (fun z : Z => f ((π₀) z.val)) := hf.comp (hπ.comp continuous_subtype_val)
  let F : ℝ≥0ˣ × X → ℝ := fun x => f (kpTraceSplitCentreEquiv e x).val
  have hF : Continuous F := hf.comp (continuous_subtype_val.comp (kpTraceSplitCentreEquiv e).continuous)
  have h1 (x : ℝ≥0ˣ × X) : f ((kpTraceSplitCentreEquiv e x).val ^ (q₀)) =
      F (Prod.map (fun t => t ^ (q₀)) (fun z => z ^ (q₀)) x) := by
    change f ((kpTraceSplitCentreEquiv e x ^ (q₀)).val) = f (kpTraceSplitCentreEquiv e (x ^ (q₀))).val
    rw [map_pow]
  have h2 (y : ℝ≥0ˣ × Y) : f ((π₀) (kpTraceSplitCentreEquiv d y).val) =
      F (Prod.map id C.quotientCentreProjection y) := by
    apply congrArg f
    apply (e).injective
    rw [C.split_projection_apply]
    change (((d) ((d).symm (y.1,y.2.val))).1, (P) (((d) ((d).symm (y.1,y.2.val))).2)) =
      (e) ((e).symm (y.1,(P) y.2.val))
    rw [ContinuousMulEquiv.apply_symm_apply,ContinuousMulEquiv.apply_symm_apply]
  unfold kpTraceSplitCentreMeasure
  rw [integral_map (show Continuous (kpTraceSplitCentreEquiv e) from (kpTraceSplitCentreEquiv e).continuous).measurable.aemeasurable hL.aestronglyMeasurable,
    integral_map (show Continuous (kpTraceSplitCentreEquiv d) from (kpTraceSplitCentreEquiv d).continuous).measurable.aemeasurable hR.aestronglyMeasurable]
  simp_rw [h1,h2]
  have hm : Measurable (Prod.map (fun t : ℝ≥0ˣ => t ^ (q₀)) (fun z : X => z ^ (q₀))) :=
    (continuous_pow _).measurable.prodMap (continuous_pow _).measurable
  rw [← integral_map hm.aemeasurable hF.aestronglyMeasurable,hmap,
    integral_map (measurable_id.prodMap hp.measurable).aemeasurable hF.aestronglyMeasurable]

end KPTraceCoverData
end Langlands.KazhdanPatterson
