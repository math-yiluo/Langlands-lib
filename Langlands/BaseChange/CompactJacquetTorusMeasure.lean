import Langlands.BaseChange.CompactJacquetLeviWeylIntegral

/-! # Transport of the regular torus measure on a Levi slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory Set _root_.Topology

universe u

section Coordinates

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n}
  (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
  (ha : IsRegularSemisimple (B.leviEmbedding F a))
  (hT : glCentralizer (B.leviEmbedding F a) = T.val.val)

local notation "Ts" => blockCentralizerTorus B a ha
local notation "e" => T.val.leviTorusProductEquiv B a ha hT

theorem leviEmbedding_leviTorusProductEquiv (x : T.val.val) :
    B.leviEmbedding F (fun i => (e x i).val) = x.val := by
  rw [← T.val.leviTorusProductEquiv_symm_val B a ha hT, ContinuousMulEquiv.symm_apply_apply]

/-- In the block coordinates of the torus, ambient regular points are regular in each block. -/
def CompactJacquetSlopeTorus.blockRegularTorusPoint (t : T.val.regularPoints) :
    ∀ i, (Ts i).regularPoints :=
  fun i => ⟨e t.val i, isRegularSemisimple_block B
    (m := fun j => (e t.val j).val)
    (by rw [leviEmbedding_leviTorusProductEquiv T a ha hT]; exact t.property) i⟩

theorem CompactJacquetSlopeTorus.mem_chamber_blockRegularTorusPoint_iff
    (t : T.val.regularPoints) :
    T.blockRegularTorusPoint a ha hT t ∈ blockWeylTorusChamber Ts ↔
      t ∈ T.val.compactJacquetSlopePoints B T.le_levi := by
  let m : B.Levi F := fun i => (e t.val i).val
  have hm : B.leviEmbedding F m = t.val.val := leviEmbedding_leviTorusProductEquiv T a ha hT t.val
  rw [T.val.mem_compactJacquetSlopePoints_iff]
  change (m ∈ compactJacquetSlopeChamber B ∧ IsRegularSemisimple (B.leviEmbedding F m)) ↔ _
  constructor
  · intro ht
    exact ⟨m, ht.1, hm⟩
  · rintro ⟨m', hm', hemb⟩
    exact ⟨(B.leviEmbedding_injective F (hemb.trans hm.symm)) ▸ hm', hm.symm ▸ t.property⟩

end Coordinates

/-- The torus measure restricted to the regular slope chamber pushes to the restricted product
of regular block torus measures. -/
def CompactJacquetTorusMeasureStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    (T : CompactJacquetSlopeTorus F B) (a : B.Levi F)
    (ha : IsRegularSemisimple (B.leviEmbedding F a))
    (hT : glCentralizer (B.leviEmbedding F a) = T.val.val)
    (μ : Measure T.val.val) (σ : ∀ i, Measure (blockCentralizerTorus B a ha i).val)
    [∀ i, SigmaFinite (σ i)],
    μ.map (T.val.leviTorusProductEquiv B a ha hT) = Measure.pi σ →
    MeasurePreserving (T.blockRegularTorusPoint a ha hT)
      ((μ.comap Subtype.val).restrict (T.val.compactJacquetSlopePoints B T.le_levi))
      ((Measure.pi fun i => (σ i).comap Subtype.val).restrict
        (blockWeylTorusChamber (blockCentralizerTorus B a ha)))

set_option maxHeartbeats 1000000 in
theorem compactJacquetTorusMeasure : CompactJacquetTorusMeasureStatement.{u} := by
  intro F _ _ _ _ n B _ _ _ _ T a ha hT μ σ hσ hμ
  let Ts := blockCentralizerTorus B a ha
  let e := T.val.leviTorusProductEquiv B a ha hT
  let Q (i : Fin B.length) := (Ts i).val
  let R (i : Fin B.length) := (Ts i).regularPoints
  let v : T.val.regularPoints → T.val.val := Subtype.val
  let ι := Pi.map (fun i => (Subtype.val : R i → Q i))
  let j := T.blockRegularTorusPoint a ha hT
  let C := T.val.compactJacquetSlopePoints B T.le_levi
  let L := blockWeylTorusChamber Ts
  let τ (i) := (σ i).comap (Subtype.val : R i → Q i)
  let _ (i : Fin B.length) : SecondCountableTopology (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let _ (i : Fin B.length) : SecondCountableTopology (Q i) :=
    IsInducing.subtypeVal.secondCountableTopology
  let _ (i : Fin B.length) : SecondCountableTopology (R i) :=
    IsInducing.subtypeVal.secondCountableTopology
  have hopen (i) : IsOpen (Ts i).regularPoints :=
    (regularSemisimpleOpenConull F (B.size i)).1.preimage continuous_subtype_val
  have hι : MeasurableEmbedding ι :=
    (IsOpenEmbedding.piMap fun i => (hopen i).isOpenEmbedding_subtypeVal).measurableEmbedding
  have hv : MeasurableEmbedding v := MeasurableEmbedding.subtype_coe
    ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hcomm : ι ∘ j = e ∘ v := rfl
  have hj : Measurable j := hι.measurable_comp_iff.mp (by
    rw [hcomm]
    exact he.measurable.comp hv.measurable)
  have himage : e '' (v '' C) = ι '' L := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨j t, (T.mem_chamber_blockRegularTorusPoint_iff a ha hT t).mpr ht, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hreg : IsRegularSemisimple (e.symm (ι y)).val := by
        rw [T.val.leviTorusProductEquiv_symm_val B a ha hT]
        exact hy.2
      let t : T.val.regularPoints := ⟨e.symm (ι y), hreg⟩
      have ht : j t = y := hι.injective (e.apply_symm_apply _)
      have htL : j t ∈ L := by rwa [ht]
      exact ⟨v t, ⟨t, (T.mem_chamber_blockRegularTorusPoint_iff a ha hT t).mp
        htL, rfl⟩, e.apply_symm_apply _⟩
  have hblock (i) : (τ i).map (Subtype.val : R i → Q i) = (σ i).restrict (Ts i).regularPoints := by
    change ((σ i).comap Subtype.val).map (Subtype.val : R i → Q i) = _
    rw [(MeasurableEmbedding.subtype_coe (hopen i).measurableSet).map_comap, Subtype.range_coe]
  let _ (i) : SigmaFinite ((τ i).map (Subtype.val : R i → Q i)) := by
    rw [hblock]
    infer_instance
  have hprod : (Measure.pi τ).map ι = (Measure.pi σ).restrict (range ι) := by
    change (Measure.pi τ).map (fun x i => (x i).val) =
      (Measure.pi σ).restrict (range (Pi.map fun i => (Subtype.val : R i → Q i)))
    rw [Measure.pi_map_pi (fun i => measurable_subtype_coe.aemeasurable),
      range_piMap, Measure.restrict_pi_pi]
    simp only [hblock, Subtype.range_coe, R]
  have hvmap : ((μ.comap v).restrict C).map v = μ.restrict (v '' C) := by
    rw [hv.restrict_comap, hv.map_comap, Measure.restrict_restrict hv.measurableSet_range,
      inter_eq_right.mpr (image_subset_range _ _)]
  have hemap : (μ.restrict (v '' C)).map e = (Measure.pi σ).restrict (ι '' L) := by
    rw [← himage, ← hμ, he.restrict_map, he.injective.preimage_image]
  have hιmap : ((Measure.pi τ).restrict L).map ι = (Measure.pi σ).restrict (ι '' L) := by
    conv_lhs => rw [← hι.injective.preimage_image L]
    rw [← hι.restrict_map, hprod, Measure.restrict_restrict_of_subset (image_subset_range _ _)]
  refine ⟨hj, hι.map_injective ?_⟩
  change (((μ.comap v).restrict C).map j).map ι = (((Measure.pi τ).restrict L).map ι)
  rw [Measure.map_map hι.measurable hj, hcomm, ← Measure.map_map he.measurable hv.measurable,
    hvmap, hemap, hιmap]

end Langlands.BaseChange
