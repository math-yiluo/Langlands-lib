import Langlands.Covering.KazhdanPatterson.KPArchOrbit
import Langlands.Group.GL.LeviCentralQuotientMeasure

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical Pointwise Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL
open Langlands.TraceFormula.ArchimedeanUnitary
variable {K : Type*} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "G" => InfiniteAdelicGL K 2
local notation "A" => ArchimedeanGL K 2
local notation "e" => archimedeanGLCoordinates K 2
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K 2

private local instance : LocallyCompactSpace G := by
  let : LocallyCompactSpace (ArchimedeanMatrix K 2) := inferInstanceAs
    (LocallyCompactSpace (Fin 2 → Fin 2 → NumberField.mixedEmbedding.mixedSpace K))
  let : LocallyCompactSpace A := (Units.isOpenEmbedding_val (R := ArchimedeanMatrix K 2)).locallyCompactSpace
  exact (e).toHomeomorph.isOpenEmbedding.locallyCompactSpace

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (ν : Measure 𝕜) [ν.IsAddHaarMeasure] (ρ : Measure (Matrix.unitaryGroup (Fin 2) 𝕜)) [ρ.IsHaarMeasure]

private theorem inverse_invariant {B : Type*} [Group B] [TopologicalSpace B] [T2Space B]
    [IsTopologicalGroup B] [CompactSpace B] [SecondCountableTopology B]
    [MeasurableSpace B] [BorelSpace B] (m : Measure B) [m.IsHaarMeasure] : m.IsInvInvariant := by
  have : m.IsMulRightInvariant := ⟨fun g =>
    Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact m ⊤
      isCompact_univ (Subgroup.mem_top g)⟩
  exact Langlands.isInvInvariant_of_isMulRightInvariant m

private theorem integral_reverse (φ : 𝕜 × U → ℂ) :
    (∫ z, φ (-z.1, z.2⁻¹) ∂ν.prod ρ) = ∫ z, φ z ∂ν.prod ρ := by
  have : ρ.IsInvInvariant := inverse_invariant ρ
  exact ((Measure.measurePreserving_neg ν).prod (Measure.measurePreserving_inv ρ)).integral_comp
    (measurableEmbedding_neg.prodMap measurableEmbedding_inv) φ

omit [MeasurableSpace G] [BorelSpace G] [NumberField K] in
theorem orbit_move (v : G → ℂ) (z : 𝕜 × U) (g : G) :
    kpOrbitIntegral (ν.prod ρ) (move P) v (move P z g) = kpOrbitIntegral (ν.prod ρ) (move P) v g := by
  refine Eq.trans ?_ (((measurePreserving_add_right ν z.1).prod
    (measurePreserving_mul_left ρ z.2)).integral_comp
    ((measurableEmbedding_addRight z.1).prodMap (measurableEmbedding_mulLeft z.2))
      (fun a => v (move P a g)))
  apply integral_congr_ae
  filter_upwards with a
  simp only [Prod.map, move, upper_add, compact_mul, mul_assoc]

/-- The integral over the upper-unipotent and right-unitary orbit of the axis at `t`. -/
def orbital (v : G → ℂ) (t : ℝ) : ℂ := kpOrbitIntegral (ν.prod ρ) (move P) v (axis P t)

omit [MeasurableSpace G] [BorelSpace G] in
theorem orbit_separated (v b : G → ℂ) (g : G) :
    kpOrbitIntegral (ν.prod ρ) (move P) (fun y => v (p y) * b (q y)) g =
      b (q g) * orbital P ν ρ v (H P g) := by
  obtain ⟨z, hz⟩ := exists_move P g
  unfold kpOrbitIntegral
  simp only [p_move, q_move, integral_mul_const, hz]
  unfold orbital
  rw [mul_comm, ← orbit_move P ν ρ v z (axis P (H P g))]; rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem continuous_orbital {v b : G → ℂ}
    (hc : Continuous (fun g => v (p g) * b (q g)))
    (hf : HasCompactSupport (fun g => v (p g) * b (q g))) (hb : b 1 ≠ 0) :
    Continuous (orbital P ν ρ v) := by
  have h := (continuous_kpOrbitIntegral (ν.prod ρ) (move P) (continuous_move P)
    (move_compact P) hc hf).comp (continuous_axis P)
  have he (t : ℝ) : orbital P ν ρ v t = (b 1)⁻¹ *
      kpOrbitIntegral (ν.prod ρ) (move P) (fun y => v (p y) * b (q y)) (axis P t) := by
    have ht : H P (axis P t) = t := by
      have hz := H_axis P t 1
      have ho : H P 1 = 0 := by simp [H, height, row]
      simpa only [mul_one, ho, add_zero] using hz
    rw [orbit_separated, ht, axis, q_p, inv_mul_cancel_left₀ hb]
  rw [funext he]
  exact continuous_const.mul h

private theorem sfinite_haar {B : Type*} [Group B] [TopologicalSpace B]
    [LocallyCompactSpace B] [SecondCountableTopology B] [MeasurableSpace B]
    (m : Measure B) [m.IsHaarMeasure] : SFinite m := by infer_instance

theorem orbital_density {v w b : G → ℂ}
    (hc : Continuous (fun g => v (p g) * b (q g)))
    (hf : HasCompactSupport (fun g => v (p g) * b (q g)))
    (hd : Continuous (fun g => w (p g) * b (q g)))
    (hj : HasCompactSupport (fun g => w (p g) * b (q g))) (hbc : Continuous b) (hb : b 1 ≠ 0)
    (t : ℝ) :
    kpHeightDensity μ (H P) (diagonal P) (fun g => v (p g) * b (q g) * b (q g)) t * orbital P ν ρ w t =
    kpHeightDensity μ (H P) (diagonal P) (fun g => w (p g) * b (q g) * b (q g)) t * orbital P ν ρ v t := by
  have : SFinite μ := sfinite_haar μ
  exact kpOrbitIntegral_density (ν.prod ρ) (move P) (continuous_move P) (move_compact P) μ
    (fun z => (-z.1, z.2⁻¹)) (integral_reverse ν ρ) (integral_move P μ) (move_move_inv P)
    (H P) (diagonal P) (continuous_H P) (continuous_diagonal P) (H_diagonal P) (H_move P)
    hc hf hd hj (hbc.comp (continuous_other P)) (continuous_orbital P ν ρ hc hf hb)
    (continuous_orbital P ν ρ hd hj hb) (orbit_separated P ν ρ v b) (orbit_separated P ν ρ w b) t

end Langlands.KazhdanPatterson.KPArchRadial
