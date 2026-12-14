import Langlands.TraceFormula.PiQuotientMeasure
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Projecting a measure onto a finite product of orbits -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Topology TraceFormula QuotientIntegration
open scoped ENNReal

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, T2Space (G i)] [∀ i, LocallyCompactSpace (G i)] [∀ i, SecondCountableTopology (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (H : ∀ i, Subgroup (G i)) [∀ i, MeasurableSpace (LeftQuotient (H i))]
  [∀ i, BorelSpace (LeftQuotient (H i))]
  {X : Type} [MeasurableSpace X] (μ : Measure X) (p : X → ∀ i, LeftQuotient (H i))

/-- The measure on the source can already incorporate a restriction away from
these places. Each right translation on the product lifts to the source. -/
def HasKPOrbitProjection : Prop :=
  Measurable p ∧
  (∀ K, IsCompact K → μ (p ⁻¹' K) < ∞) ∧
  ∀ g : ∀ i, G i, ∃ t : X → X, MeasurePreserving t μ μ ∧
    ∀ x i, p (t x) i = rightTranslate (H i) (g i) (p x i)

variable {H μ p}

/-- A common scalar for all pure tensors, allowing a null source. -/
theorem HasKPOrbitProjection.factor (hp : HasKPOrbitProjection H μ p)
    (hH : ∀ i, IsClosed (H i : Set (G i)))
    (dG : ∀ i, Measure (G i)) [∀ i, (dG i).IsHaarMeasure] [∀ i, (dG i).IsMulRightInvariant]
    (dH : ∀ i, Measure (H i)) [∀ i, (dH i).IsHaarMeasure] [∀ i, (dH i).IsMulRightInvariant]
    (ν : ∀ i, Measure (LeftQuotient (H i))) (hc : ∀ i, IsCompatible (H i) (dG i) (dH i) (ν i)) :
    ∃ m : ℂ, ∀ F : ∀ i, LeftQuotient (H i) → ℂ, (∀ i, Measurable (F i)) →
      (∫ x, ∏ i, F i (p x i) ∂μ) = m * ∏ i, ∫ q, F i q ∂ν i := by
  let C := Subgroup.pi Set.univ H
  have hC (g : ∀ i, G i) : g ∈ C ↔ ∀ i, g i ∈ H i := by simp [C, Subgroup.mem_pi]
  have hcl := isClosed_of_forall_mem_iff H C hC hH
  let : LocallyCompactSpace C := hcl.locallyCompactSpace
  let : SecondCountableTopology C := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : MeasurableSpace (LeftQuotient C) := borel _
  let : BorelSpace (LeftQuotient C) := ⟨rfl⟩
  let : T2Space (LeftQuotient C) := leftQuotient_t2Space C hcl
  let : LocallyCompactSpace (LeftQuotient C) := leftQuotient_locallyCompactSpace C
  let : SecondCountableTopology (LeftQuotient C) := (leftQuotient_isOpenQuotientMap C).secondCountableTopology
  let : ∀ i, SecondCountableTopology (LeftQuotient (H i)) := fun i =>
    (leftQuotient_isOpenQuotientMap (H i)).secondCountableTopology
  let : ∀ i, LocallyCompactSpace (LeftQuotient (H i)) := fun i => leftQuotient_locallyCompactSpace _
  let : ∀ i, (ν i).Regular := fun i => (hc i).regular
  let : ∀ i, SigmaFinite (ν i) := fun i => inferInstance
  let e := piLeftQuotientHomeomorph H C hC
  obtain ⟨dC, h₁, h₂, -, η, hη, he⟩ := exists_compatible_piLeftQuotient H C hC hH dG dH
    (fun i => inferInstance) (fun i => inferInstance) ν hc
  let : dC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : η.Regular := hη.regular
  let q := e.symm ∘ p
  have hq : Measurable q := e.symm.continuous.measurable.comp hp.1
  have hfin : IsFiniteMeasureOnCompacts (μ.map q) := ⟨fun K hK => by
    rw [Measure.map_apply hq hK.measurableSet, show q ⁻¹' K = p ⁻¹' (e '' K) by
      ext x
      constructor
      · exact fun h => ⟨_, h, e.apply_symm_apply _⟩
      · rintro ⟨y, hy, heq⟩
        change e.symm (p x) ∈ K
        rwa [← heq, e.symm_apply_apply]]
    exact hp.2.1 _ (hK.image e.continuous)⟩
  let : (μ.map q).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have hi (g : ∀ i, G i) : MeasurePreserving (rightTranslate C g) (μ.map q) (μ.map q) := by
    obtain ⟨t, ht, ht'⟩ := hp.2.2 g
    have heq : rightTranslate C g ∘ q = q ∘ t := by
      funext x
      apply e.injective
      have he' (y : LeftQuotient C) : e (rightTranslate C g y) =
          Pi.map (fun i => rightTranslate (H i) (g i)) (e y) := by
        induction y using Quotient.inductionOn with
        | h y => rfl
      simp only [Function.comp_apply, he', q, e.apply_symm_apply]
      exact funext fun i => (ht' x i).symm
    have hm := (hη.right_invariant g).measurable
    refine ⟨hm, ?_⟩
    rw [Measure.map_map hm hq, heq, ← Measure.map_map hq ht.measurable, ht.map_eq]
  have hs : ∃ c : ℝ, 0 ≤ c ∧ μ.map q = ENNReal.ofReal c • η := by
    by_cases hz : μ.map q = 0
    · exact ⟨0, le_rfl, by simp [hz]⟩
    obtain ⟨c, hc', heq⟩ := exists_pos_smul_eq_of_rightInvariant_quotient C hcl dC
      (μ.map q) η hz hη.nonzero hi hη.right_invariant
    exact ⟨c, hc'.le, heq⟩
  obtain ⟨c, hc', heq⟩ := hs
  refine ⟨c, fun F hF => ?_⟩
  have hprod : Measurable (fun y : ∀ i, LeftQuotient (H i) => ∏ i, F i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hF i).comp (measurable_pi_apply i)
  have hmap : μ.map p = ENNReal.ofReal c • Measure.pi ν := by
    rw [← he.map_eq, ← Measure.map_smul, ← heq, Measure.map_map e.continuous.measurable hq]
    simp [q, e, Function.comp_def]
    exact he.measurable.aemeasurable
  rw [← integral_map hp.1.aemeasurable hprod.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal hc', Complex.real_smul,
    integral_fintype_prod_eq_prod F]

end Langlands.KazhdanPatterson
