import Langlands.BaseChange.CompactJacquetSlopeWeylFibers

/-! # The Weyl pushforward on an ordered slope chamber -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Jacquet MeasureTheory QuotientIntegration Set _root_.Topology
open scoped ENNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

namespace WeylTorus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  (T : WeylTorus F n) (B : BlockShape n) (hT : T.val ≤ B.leviSubgroup F)

/-- Restricting the ordinary Weyl map to the open chamber preserves its
local branch identities and gives the Levi Weyl order as multiplicity. -/
theorem map_compactJacquetSlopeOrbitMap {μ ρT} (h : T.HasOrdinaryLocalPushforwards μ ρT) :
    (ρT.comap (Prod.map id (Subtype.val : T.compactJacquetSlopePoints B hT →
      T.regularPoints))).map (T.compactJacquetSlopeOrbitMap B hT) =
      (Nat.card (T.LeviRationalWeylGroup B) : ℝ≥0∞) •
        μ.restrict (range (T.compactJacquetSlopeOrbitMap B hT)) := by
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  let : SecondCountableTopology (LeftQuotient T.val) :=
    (leftQuotient_isOpenQuotientMap T.val).secondCountableTopology
  let : SecondCountableTopology T.val := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology T.regularPoints := IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (T.compactJacquetSlopePoints B hT) :=
    IsInducing.subtypeVal.secondCountableTopology
  let C := T.compactJacquetSlopePoints B hT
  let p := T.ordinaryOrbitMap
  let j : LeftQuotient T.val × C → LeftQuotient T.val × T.regularPoints :=
    Prod.map id Subtype.val
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap (T.isOpen_compactJacquetSlopePoints B hT).isOpenEmbedding_subtypeVal
  have he := hj.measurableEmbedding
  have hp : Measurable p := T.continuous_ordinaryOrbitMap.measurable
  change (ρT.comap j).map (p ∘ j) = _
  obtain ⟨hd, hfiber⟩ := compactJacquetSlopeWeylFibers F n B T hT
  refine Analysis.map_eq_smul_restrict_range_of_locally (p ∘ j) _ μ
    (hp.comp he.measurable) ?_ hd hfiber
  intro x
  obtain ⟨W, hx, hW, hbranch, hmap⟩ := h (j x)
  let V := j ⁻¹' W
  have hV : IsOpen V := hW.preimage hj.continuous
  have hjW : IsOpenEmbedding (fun z : V => (⟨j z.val, z.property⟩ : W)) :=
    hj.restrict (fun _ hz => hz) hV
  have hbranchV : MeasurableEmbedding (fun z : V => (p ∘ j) z.val) :=
    (hbranch.comp hjW).measurableEmbedding
  refine ⟨V, hx, hV, hbranchV, ?_⟩
  let I := (p ∘ j) '' V
  have hI : MeasurableSet I := by
    rw [show I = range (fun z : V => (p ∘ j) z.val) by
      ext y
      exact ⟨fun ⟨z, hz, heq⟩ => ⟨⟨z, hz⟩, heq⟩, fun ⟨z, heq⟩ => ⟨z, z.property, heq⟩⟩]
    exact hbranchV.measurableSet_range
  have hpre : p ⁻¹' I ∩ W = W ∩ range j := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, heq⟩, hy⟩
      have hzy : (⟨j z, hz⟩ : W) = ⟨y, hy⟩ := hbranch.injective heq
      exact ⟨hy, z, congrArg Subtype.val hzy⟩
    · rintro ⟨hy, z, rfl⟩
      exact ⟨⟨z, hy, rfl⟩, hy⟩
  have hsub : I ⊆ p '' W := by
    rintro y ⟨z, hz, rfl⟩
    exact ⟨j z, hz, rfl⟩
  change ((ρT.comap j).restrict (j ⁻¹' W)).map (p ∘ j) = μ.restrict I
  rw [← Measure.map_map hp he.measurable, ← he.restrict_map, he.map_comap,
    Measure.restrict_restrict hW.measurableSet, ← hpre,
    ← Measure.restrict_restrict (hp hI), ← Measure.restrict_map hp hI,
    hmap, Measure.restrict_restrict_of_subset hsub]

end WeylTorus

/-- Local ordinary Weyl pushforwards give the measure on each ambient
conjugation image of a torus chamber. -/
def CompactJacquetSlopeWeylMeasureStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (B : BlockShape n) (T : WeylTorus F n) (hT : T.val ≤ B.leviSubgroup F)
    (μ : Measure (GeneralLinear n F))
    (ρT : Measure (LeftQuotient T.val × T.regularPoints)),
    T.HasOrdinaryLocalPushforwards μ ρT →
      (ρT.comap (Prod.map id (Subtype.val : T.compactJacquetSlopePoints B hT →
        T.regularPoints))).map (T.compactJacquetSlopeOrbitMap B hT) =
        (Nat.card (T.LeviRationalWeylGroup B) : ℝ≥0∞) •
          μ.restrict (range (T.compactJacquetSlopeOrbitMap B hT))

theorem compactJacquetSlopeWeylMeasure : CompactJacquetSlopeWeylMeasureStatement.{u} :=
  fun _ _ _ _ _ _ _ _ B T hT _ _ h => T.map_compactJacquetSlopeOrbitMap B hT h

end Langlands.BaseChange
