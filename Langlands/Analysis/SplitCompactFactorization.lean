import Langlands.Analysis.CompactInductionRows
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Global.LeftCosetSemidirectHaarDensity

/-! # Compact induction coordinates from a split quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped NNReal

namespace Langlands.Analysis
open Langlands.Global.LeftCosetSpace.Semidirect

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E]
  {Q L : Subgroup G} {π : Q →* Multiplicative E}

/-- A compact factorization and a split real vector quotient of its
closed factor. -/
structure SplitCompactFactorization (Q L : Subgroup G) (π : Q →* Multiplicative E) where
  closed : IsClosed (Q : Set G)
  compact : IsCompact (L : Set G)
  factor : ∀ g : G, ∃ q ∈ Q, ∃ k ∈ L, g = q * k
  continuous : Continuous π
  s : Multiplicative E →* Q
  right : ∀ t, π (s t) = t
  continuous_s : Continuous s

namespace SplitCompactFactorization

variable (P : SplitCompactFactorization Q L π)

/-- Coordinates in the closed subgroup with the section on the left. -/
def product : π.ker × E ≃ₜ Q :=
  (Homeomorph.prodComm π.ker (Multiplicative E)).trans
    (complementFirstHomeomorph π.ker.subtype P.s π P.right
      (fun q h => ⟨⟨q,h⟩,rfl⟩) (fun z => z.property) IsEmbedding.subtypeVal P.continuous_s P.continuous)

theorem product_apply (q : π.ker × E) : P.product q = P.s (Multiplicative.ofAdd q.2) * q.1.val := by
  exact complementFirstHomeomorph_apply π.ker.subtype P.s π P.right
    (fun y h => ⟨⟨y,h⟩,rfl⟩) (fun z => z.property) IsEmbedding.subtypeVal P.continuous_s
    P.continuous (Multiplicative.ofAdd q.2,q.1)

theorem proper : IsProperMap (fun q : π.ker × E =>
    (P.s (Multiplicative.ofAdd q.2) : G) * (q.1.val : G)) := by
  have h := (P.closed.isClosedEmbedding_subtypeVal.comp P.product.isClosedEmbedding).isProperMap
  convert h using 1
  funext q
  simp only [Function.comp_apply, product_apply, Subgroup.coe_mul]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace E] [BorelSpace E]

private local instance : MeasurableSpace (Multiplicative E) := ‹MeasurableSpace E›
private local instance : BorelSpace (Multiplicative E) := ‹BorelSpace E›

/-- Haar measure on the kernel times Lebesgue measure pushes forward to
left Haar measure on the closed factor. -/
theorem haar_product (η : Measure π.ker) [η.IsHaarMeasure] [SFinite η] :
    ((η.prod volume).map P.product).IsHaarMeasure := by
  let : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology π.ker := TopologicalSpace.Subtype.secondCountableTopology _
  let v : Measure (Multiplicative E) := (volume : Measure E)
  let : SFinite v := inferInstanceAs (SFinite (volume : Measure E))
  let : IsHaarMeasure v := {
    toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure E))
    map_mul_left_eq_self := fun x => map_add_left_eq_self (volume : Measure E) x.toAdd
    toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure (volume : Measure E)) }
  let H := complementFirstHomeomorph π.ker.subtype P.s π P.right
    (fun q h => ⟨⟨q,h⟩,rfl⟩) (fun z => z.property) IsEmbedding.subtypeVal P.continuous_s P.continuous
  have h : ((v.prod η).map H).IsHaarMeasure :=
    isHaarMeasure_map_complementFirst _ _ _ _ _ _ _ _ _ η v
  change ((η.prod v).map (H ∘ Prod.swap)).IsHaarMeasure
  rw [← Measure.map_map H.continuous.measurable measurable_swap, Measure.measurePreserving_swap.map_eq]
  exact h

variable [T2Space G] [LocallyCompactSpace G]

/-- Normalize Haar measure on the kernel so the given group and compact
measures are unchanged. The last variable has ordinary volume. -/
theorem exists_coordinates (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure L) [ν.IsHaarMeasure] :
    ∃ η : Measure π.ker, η.IsHaarMeasure ∧
      ∃ C : CompactInductionCoordinates μ ν (η.prod (volume : Measure E)),
        (∀ k, C.k k = k.val) ∧ ∀ k z t, C.j (k,z,t) =
          (P.s (Multiplicative.ofAdd t) : G) * (z.val : G) * k.val := by
  let : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology π.ker := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology L := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace Q := P.closed.locallyCompactSpace
  let : CompactSpace L := isCompact_iff_compactSpace.mp P.compact
  have hclosed : IsClosed (π.ker : Set Q) := isClosed_singleton.preimage P.continuous
  let : LocallyCompactSpace π.ker := hclosed.locallyCompactSpace
  let η : Measure π.ker := Measure.haar
  let μQ := (η.prod volume).map P.product
  let : IsHaarMeasure μQ := P.haar_product η
  obtain ⟨c,hc,h⟩ := Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod
    μ Q P.closed L P.compact P.factor μQ ν
  let j : Q × L → G := fun p => p.1.val * p.2.val
  have hj : Measurable j := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).measurable
  have h₁ : MeasurePreserving P.product ((c • η).prod volume) (c • μQ) := by
    refine ⟨P.product.continuous.measurable,?_⟩
    rw [Measure.prod_smul_left,Measure.map_smul _ P.product.continuous.measurable.aemeasurable]
  have h₂ : MeasurePreserving j ((c • μQ).prod ν) μ := by
    refine ⟨hj,?_⟩
    rw [Measure.prod_smul_left,Measure.map_smul _ hj.aemeasurable]
    exact h.symm
  have h₃ := h₂.comp ((h₁.prod (MeasurePreserving.id ν)).comp Measure.measurePreserving_swap)
  refine ⟨c • η, IsHaarMeasure.nnreal_smul η hc.ne', ⟨Subtype.val,_,h₃⟩,fun _ => rfl,?_⟩
  intro k z t
  simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.map_apply, id_eq, j,
    product_apply, Subgroup.coe_mul]

end SplitCompactFactorization
end Langlands.Analysis
