import Langlands.Representation.Archimedean.FiniteIndexHilbertInduction
import Langlands.Representation.Archimedean.IndexTwoInduction
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Measure.Comap
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Square-integrability of finite-index induced coefficients -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (H : Subgroup G) (π : H →* (E →L[ℂ] E))

omit [IsTopologicalGroup G] in
private theorem memLp_subgroupExtendByZero_coefficient [MeasurableSpace H] [BorelSpace H]
    (hopen : IsOpen (H : Set G)) (μ : Measure G) (x y : E)
    (hLp : MemLp (fun h => ⟪x, π h y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G))) :
    MemLp (fun g => ⟪x, subgroupExtendByZero H π g y⟫_ℂ) 2 μ := by
  have hmeas : MeasurableEmbedding (Subtype.val : H → G) :=
    hopen.isOpenEmbedding_subtypeVal.measurableEmbedding
  let f (g : G) : ℂ := ⟪x, subgroupExtendByZero H π g y⟫_ℂ
  have hf : MemLp f 2 (μ.restrict (H : Set G)) := by
    have hrange : Set.range (Subtype.val : H → G) = (H : Set G) := Subtype.range_val
    rw [← hrange, ← hmeas.map_comap]
    apply hmeas.memLp_map_measure_iff.mpr
    have hcomp : f ∘ (Subtype.val : H → G) = fun h : H => ⟪x, π h y⟫_ℂ := by
      funext h
      simp [f, Function.comp_apply, subgroupExtendByZero_of_mem H π h.property]
    simpa only [hcomp] using hLp
  have hind : (H : Set G).indicator f = f := by
    funext g
    by_cases hg : g ∈ H
    · exact Set.indicator_of_mem hg _
    · simp [Set.indicator_of_notMem hg, f, subgroupExtendByZero_of_not_mem H π hg]
  have h := (memLp_indicator_iff_restrict hopen.measurableSet.nullMeasurableSet).mpr hf
  rwa [hind] at h

variable [H.Normal] [Fintype (G ⧸ H)]

local notation "Q" => G ⧸ H
local notation "P" => PiLp 2 (fun _ : Q => E)
local notation "qmap" => QuotientGroup.mk' H

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Fintype (G ⧸ H)] in
private theorem cosetRepresentative_mul_inv_mem_iff (q r : Q) (g : G) :
    q.out * g * r.out⁻¹ ∈ H ↔ q * qmap g = r := by
  have hout (s : Q) : qmap s.out = s := QuotientGroup.out_eq' s
  rw [← QuotientGroup.eq_one_iff]
  change qmap (q.out * g * r.out⁻¹) = 1 ↔ q * qmap g = r
  rw [map_mul, map_mul, map_inv, hout, hout, mul_inv_eq_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem finiteIndexInducedAction_coefficient (x y : P) (g : G) :
    ⟪x, finiteIndexInducedAction H π g y⟫_ℂ =
      ∑ q : Q, ∑ r : Q, ⟪x q, subgroupExtendByZero H π (q.out * g * r.out⁻¹) (y r)⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, finiteIndexInducedAction_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (q * qmap g)]
  · rw [subgroupExtendByZero_of_mem H π
      ((cosetRepresentative_mul_inv_mem_iff H q _ g).mpr rfl)]
    rfl
  · intro r _ hr
    rw [subgroupExtendByZero_of_not_mem H π (fun hm =>
      hr ((cosetRepresentative_mul_inv_mem_iff H q r g).mp hm).symm)]
    simp
  · simp

/-- Induction takes square-integrable coefficients for the subgroup Haar
measure to square-integrable coefficients for the ambient Haar measure. -/
theorem memLp_coefficient_finiteIndexInducedAction [MeasurableSpace H] [BorelSpace H]
    (hopen : IsOpen (H : Set G)) (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hLp : ∀ x y, MemLp (fun h => ⟪x, π h y⟫_ℂ) 2 (μ.comap (Subtype.val : H → G)))
    (x y : P) :
    MemLp (fun g => ⟪x, finiteIndexInducedAction H π g y⟫_ℂ) 2 μ := by
  simp only [finiteIndexInducedAction_coefficient]
  refine memLp_finsetSum _ fun q _ => memLp_finsetSum _ fun r _ => ?_
  have h := memLp_subgroupExtendByZero_coefficient H π hopen μ _ _ (hLp (x q) (y r))
  exact h.comp_measurePreserving ((measurePreserving_mul_left μ q.out).mul_right μ r.out⁻¹)

end Langlands.Archimedean
