import Langlands.Analysis.CompactSubgroupAverageDuality
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Reproduction from a finite-dimensional compact orbit

A vector in a continuous compact orbit of finite-dimensional span is a weighted
average of that orbit. The argument applies to any continuous map with such span. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Langlands.Analysis

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G} [CompactSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Every value of a continuous map of finite-dimensional span is a weighted integral of
that map over the compact subgroup, for a finite measure positive on nonempty open sets. -/
def CompactOrbitReproductionStatement
    {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {K : Subgroup G} [CompactSpace K] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (ν : Measure K) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] : Prop :=
  ∀ (F : C(K, E)), FiniteDimensional ℂ (Submodule.span ℂ (Set.range F)) →
    ∀ k : K, ∃ a : C(K, ℂ), (∫ l, a l • F l ∂ν) = F k

theorem compactOrbitReproduction (ν : Measure K) [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] :
    CompactOrbitReproductionStatement (E := E) ν := by
  intro F hF k
  let W := Submodule.span ℂ (Set.range F)
  let : FiniteDimensional ℂ W := hF
  let F' : K → W := fun l => ⟨F l, Submodule.subset_span (Set.mem_range_self l)⟩
  have hF' : Continuous F' := F.continuous.subtype_mk _
  have hInt (a : C(K, ℂ)) : Integrable (fun l => a l • F' l) ν :=
    CompactAverage.integrable_of_continuous ν (a.continuous.smul hF')
  let T : C(K, ℂ) →ₗ[ℂ] W :=
    { toFun := fun a => ∫ l, a l • F' l ∂ν
      map_add' := fun a b => by
        change (∫ l, (a l + b l) • F' l ∂ν) = _
        simpa only [add_smul] using integral_add (hInt a) (hInt b)
      map_smul' := fun c a => by
        change (∫ l, (c * a l) • F' l ∂ν) = _
        simp only [mul_smul, integral_smul, RingHom.id_apply] }
  have horth : F' k ∈ T.rangeᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    let b : C(K, ℂ) := ⟨fun l => inner ℂ w (F' l), (innerSL ℂ w).continuous.comp hF'⟩
    let a : C(K, ℂ) := ⟨fun l => (starRingEnd ℂ) (b l), Complex.continuous_conj.comp b.continuous⟩
    have hzero := (Submodule.mem_orthogonal' T.range w).mp hw (T a) ⟨a, rfl⟩
    have hpair := (innerSL ℂ w).integral_comp_comm (hInt a)
    have hsq : ∫ l, (starRingEnd ℂ) (b l) * b l ∂ν = 0 := by
      change (∫ l, a l * inner ℂ w (F' l) ∂ν) = 0
      simpa only [innerSL_apply_apply, inner_smul_right] using hpair.trans hzero
    exact CompactAverage.eq_zero_of_integral_conj_mul_self ν b hsq k
  rw [Submodule.orthogonal_orthogonal] at horth
  obtain ⟨a, ha⟩ := horth
  refine ⟨a, ?_⟩
  calc
    (∫ l, a l • F l ∂ν) = ∫ l, W.subtypeL (a l • F' l) ∂ν := rfl
    _ = W.subtypeL (T a) := W.subtypeL.integral_comp_comm (hInt a)
    _ = F k := congrArg W.subtypeL ha

end Langlands.Analysis
