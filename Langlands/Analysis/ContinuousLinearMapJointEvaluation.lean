import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Compactness.LocallyCompact

/-!
# Joint evaluation for pointwise continuous families of continuous linear forms
-/

open Filter Set Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {X V : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [ContinuousSMul ℂ V] [BarrelledSpace ℂ V]

/-- Pointwise continuous families of continuous linear forms on a barrelled space have
jointly continuous evaluation when the parameter space is locally compact. -/
theorem continuous_jointEvaluation (L : X → V →L[ℂ] ℂ)
    (hL : ∀ v, Continuous (fun x => L x v)) :
    Continuous (fun p : X × V => L p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C, hC, hCp⟩ := exists_compact_mem_nhds p.1
  let family (x : C) : V →L[ℂ] ℂ := L x
  have hbounded (v : V) : Bornology.IsVonNBounded ℂ (range fun x : C => family x v) := by
    simpa only [image_eq_range (fun x : X => L x v) C] using
      (hC.image (hL v)).isVonNBounded ℂ
  have hEqui := (PolynormableSpace.banach_steinhaus (𝓕 := family) hbounded).equicontinuous p.2
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro δ hδ
  have hinput : ∀ᶠ q : X × V in 𝓝 p, ∀ i : C,
      dist (family i p.2) (family i q.2) < δ / 2 := continuous_snd.continuousAt <|
    Metric.equicontinuousAt_iff_right.mp hEqui (δ / 2) (half_pos hδ)
  have hparam : ∀ᶠ q : X × V in 𝓝 p, dist (L q.1 p.2) (L p.1 p.2) < δ / 2 :=
    Metric.tendsto_nhds.mp ((hL p.2).comp continuous_fst).continuousAt (δ / 2) (half_pos hδ)
  have hmem : ∀ᶠ q : X × V in 𝓝 p, q.1 ∈ C := continuous_fst.continuousAt hCp
  filter_upwards [hmem, hinput, hparam] with q hq hqInput hqParam
  have hdist : dist (L q.1 q.2) (L q.1 p.2) < δ / 2 :=
    (dist_comm _ _).trans_lt (hqInput ⟨q.1, hq⟩)
  exact (dist_triangle (L q.1 q.2) (L q.1 p.2) (L p.1 p.2)).trans_lt
    (by simpa only [add_halves] using add_lt_add hdist hqParam)

/-- Evaluation of a pointwise continuous family of continuous linear forms as a
continuous map on the product of the parameter and vector spaces. -/
def jointEvaluation (L : X → V →L[ℂ] ℂ)
    (hL : ∀ v, Continuous (fun x => L x v)) : C(X × V, ℂ) :=
  ⟨fun p => L p.1 p.2, continuous_jointEvaluation L hL⟩

end Langlands.Analysis
