import Langlands.Analysis.Local.WeilQuotientFibration
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Kernel and Bochner formula for the fibres of an abelian quotient -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.QuotientIntegration

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G D : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [LocallyCompactSpace D] [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  (q : G →* D) (J T : Subgroup G) (R : G → Subgroup J)
  [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
  [MeasurableSpace (LeftQuotient T)] [BorelSpace (LeftQuotient T)]
  [MeasurableSpace (LeftQuotient (T.map q))] [BorelSpace (LeftQuotient (T.map q))]
  [MeasurableSpace (LeftQuotient (J.subgroupOf T))] [BorelSpace (LeftQuotient (J.subgroupOf T))]
  [∀ g, MeasurableSpace (LeftQuotient (R g))] [∀ g, BorelSpace (LeftQuotient (R g))]
  (ι : ∀ g, LeftQuotient (R g) → LeftQuotient T)
  (μG : Measure G) (μD : Measure D) (μJ : Measure J) (μT : Measure T)
  (μY : Measure (T.map q)) (μS : Measure (J.subgroupOf T))
  (ν : Measure (LeftQuotient T)) (β : Measure (LeftQuotient (T.map q)))
  (ω : ∀ g, Measure (LeftQuotient (R g)))
  [μJ.IsMulRightInvariant] [μS.IsMulRightInvariant]
  [μT.IsMulRightInvariant] [μY.IsMulRightInvariant]
variable {q J T R ι μG μD μJ μT μY μS ν β ω}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant] [μD.IsHaarMeasure]
  [μJ.IsHaarMeasure] [μT.IsHaarMeasure] [μY.IsHaarMeasure] [μS.IsHaarMeasure]
  (M : IsWeilFibration q J T R ι μG μD μJ μT μY μS ν β ω)
  (l : LeftQuotient (T.map q) → G) (hl : ∀ b, leftQuotientMap _ (q (l b)) = b)

open ProbabilityTheory
open scoped ProbabilityTheory

include M l hl

/-- The measure obtained by pushing forward the fibre measure is independent
of the lift and varies measurably over the base. -/
theorem IsWeilFibration.measurable_map_fibre :
    Measurable (fun b => (ω (l b)).map (ι (l b))) := by
  refine Measure.measurable_measure.mpr fun s hs => ?_
  obtain ⟨a, ha, he, -⟩ := M.exists_lintegral (s.indicator 1) (measurable_one.indicator hs)
  convert ha using 1
  funext b
  have hm := (M.continuous_inclusion (l b)).measurable
  rw [← hl b, he, ← lintegral_map (measurable_one.indicator hs) hm,
    lintegral_indicator_one hs, hl]

/-- The kernel of actual fibre measures, for an arbitrary system of lifts. -/
def IsWeilFibration.kernel : Kernel (LeftQuotient (T.map q)) (LeftQuotient T) :=
  ⟨fun b => (ω (l b)).map (ι (l b)), M.measurable_map_fibre l hl⟩

/-- Every representative computes the same kernel value. -/
theorem IsWeilFibration.kernel_mk (g : G) :
    M.kernel l hl (leftQuotientMap _ (q g)) = (ω g).map (ι g) := by
  ext s hs
  obtain ⟨a, -, he, -⟩ := M.exists_lintegral (s.indicator 1) (measurable_one.indicator hs)
  have he' (x : G) : a (leftQuotientMap _ (q x)) = (ω x).map (ι x) s := by
    rw [he, ← lintegral_map (measurable_one.indicator hs) (M.continuous_inclusion x).measurable,
      lintegral_indicator_one hs]
  change (ω (l _)).map (ι (l _)) s = _
  rw [← he', hl, he']

/-- The kernel integrates to the prescribed ambient quotient measure. -/
theorem IsWeilFibration.kernel_comp : M.kernel l hl ∘ₘ β = ν := by
  ext s hs
  obtain ⟨a, -, he, hi⟩ := M.exists_lintegral (s.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at hi
  rw [Measure.bind_apply hs (M.kernel l hl).aemeasurable, hi]
  refine lintegral_congr fun b => ?_
  have h := he (l b)
  rw [hl, ← lintegral_map (measurable_one.indicator hs) (M.continuous_inclusion (l b)).measurable,
    lintegral_indicator_one hs] at h
  exact h.symm

/-- The fibre kernel is finite on compact sets, hence s-finite. -/
theorem IsWeilFibration.isSFiniteKernel : IsSFiniteKernel (M.kernel l hl) := by
  have : T2Space (LeftQuotient T) := leftQuotient_t2Space T M.closedT
  have : LocallyCompactSpace (LeftQuotient T) := leftQuotient_locallyCompactSpace T
  have := _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap T)
  apply kernel_isSFinite_of_compact_finite
  intro b C hC
  obtain ⟨_, _, _, _, -, -, hc⟩ := M.fibre (l b)
  have := hc.regular
  change (ω (l b)).map (ι (l b)) C ≠ ⊤
  rw [Measure.map_apply (M.continuous_inclusion (l b)).measurable hC.measurableSet]
  exact (M.isCompact_preimage (l b) hC).measure_lt_top.ne

/-- The iterated Bochner integral for an integrable function. -/
theorem IsWeilFibration.integral_formula {f : LeftQuotient T → ℂ}
    (hf : Measurable f) (hi : Integrable f ν) :
    let a := fun b => ∫ z, f (ι (l b) z) ∂ω (l b)
    Integrable a β ∧ (∫ x, f x ∂ν) = ∫ b, a b ∂β := by
  have : T2Space (LeftQuotient (T.map q)) := leftQuotient_t2Space _ M.closedY
  have : LocallyCompactSpace (LeftQuotient (T.map q)) := leftQuotient_locallyCompactSpace _
  have : SecondCountableTopology (LeftQuotient (T.map q)) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap (T.map q))
  have := M.base.regular
  have := M.isSFiniteKernel l hl
  let κ := M.kernel l hl
  have hi' : Integrable f ((κ ∘ₖ Kernel.const Unit β) ()) := by
    rwa [Kernel.comp_const, Kernel.const_apply, M.kernel_comp l hl]
  have ha : (fun b => ∫ z, f (ι (l b) z) ∂ω (l b)) = fun b => ∫ x, f x ∂κ b := by
    funext b
    exact (integral_map (M.continuous_inclusion (l b)).measurable.aemeasurable
      hf.stronglyMeasurable.aestronglyMeasurable).symm
  dsimp only
  rw [ha]
  refine ⟨hi'.integral_comp, ?_⟩
  have he := Kernel.integral_comp hi'
  rw [Kernel.comp_const, Kernel.const_apply, M.kernel_comp l hl, Kernel.const_apply] at he
  exact he

/-- Continuous compactly supported tests are integrable on every fibre,
and their fibre integrals are integrable and recover the ambient integral. -/
theorem IsWeilFibration.integral_formula_compact (f : LeftQuotient T → ℂ)
    (hf : Continuous f) (hs : HasCompactSupport f) :
    let a := fun b => ∫ z, f (ι (l b) z) ∂ω (l b)
    (∀ b, Integrable (fun z => f (ι (l b) z)) (ω (l b))) ∧
      Integrable f ν ∧ Integrable a β ∧ (∫ x, f x ∂ν) = ∫ b, a b ∂β := by
  have := M.ambient.regular
  have hi : Integrable f ν := hf.integrable_of_hasCompactSupport hs
  refine ⟨fun b => ?_, hi, M.integral_formula l hl hf.measurable hi⟩
  obtain ⟨_, _, _, _, -, -, hc⟩ := M.fibre (l b)
  have := hc.regular
  have : T2Space (LeftQuotient (R (l b))) := leftQuotient_t2Space _ (M.closedR (l b))
  apply (hf.comp (M.continuous_inclusion (l b))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (M.isCompact_preimage (l b) hs)
  exact fun z hz => subset_tsupport f hz

end Langlands.QuotientIntegration
