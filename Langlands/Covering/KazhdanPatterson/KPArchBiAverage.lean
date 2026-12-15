import Langlands.Covering.KazhdanPatterson.KPArchSingular

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Function
open scoped Classical ComplexConjugate Matrix.Norms.Operator Manifold ContDiff Real

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Global

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜

private local instance msK : MeasurableSpace (unitaryCompact 𝕜 2) := borel _
private local instance bsK : BorelSpace (unitaryCompact 𝕜 2) := ⟨rfl⟩
open Langlands.TraceFormula.ArchimedeanUnitary Langlands.Global.ArchimedeanGL
local notation "Test" => SmoothCompactKernel K 2
local notation "q" => KPArchFactors.q (factors P)
variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]

private def compactHom : unitaryCompact 𝕜 2 →* U where
  toFun k := ⟨k.val.val, k.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem compact_push (m : Measure (unitaryCompact 𝕜 2)) [m.IsHaarMeasure] [IsFiniteMeasure m] :
    (m.map compactHom).IsHaarMeasure := by
  refine Measure.isHaarMeasure_map_of_isFiniteMeasure m compactHom
    ((Units.continuous_val.comp continuous_subtype_val).subtype_mk _) ?_
  intro k
  exact ⟨⟨Unitary.toUnits k, k.property⟩, rfl⟩

omit [NumberField K] in
instance unitaryLaw_haar : (unitaryLaw P).IsHaarMeasure := by
  cases P with
  | ofIsReal _ => exact compact_push (RealPrincipalSeriesDuality.haarK 2)
  | ofIsComplex _ => exact compact_push (ComplexDuality.unitaryHaar 2)

/-- Independent compact translations on both sides at the selected infinite place. -/
def biAverage (f : Test) (g : G) : ℂ :=
  ∫ k, leftAverage P f (g * compact P k) ∂unitaryLaw P

theorem leftAverage_mul (f : Test) (k : U) (g : G) :
    leftAverage P f (compact P k * g) = leftAverage P f g := by
  unfold leftAverage
  rw [← integral_mul_left_eq_self (fun l => f.val.val ((compact P l)⁻¹ * (compact P k * g))) k]
  simp only [compact_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem biAverage_mul (f : Test) (k l : U) (g : G) :
    biAverage P f (compact P k * g * compact P l) = biAverage P f g := by
  unfold biAverage
  rw [← integral_mul_left_eq_self (fun a => leftAverage P f (g * compact P a)) l]
  simp only [compact_mul, mul_assoc, leftAverage_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ν : Measure 𝕜) [ν.IsAddHaarMeasure]

theorem integral_biAverage (f : Test) (u : G) :
    (∫ x, biAverage P f (upper P x * q u) ∂ν) = singular P ν (unitaryLaw P) f u := by
  have he (z : 𝕜 × U) : move P z (axis P 0) * q u = move P z (q u) := by
    have hc := factors_commute P u (compact P z.2)
    rw [p_compact] at hc
    simp only [move, axis_zero, mul_one, mul_assoc, hc.eq]
  obtain ⟨hc, hf⟩ := leftAverage_continuous_compact P f
  have hi : Integrable (fun z => leftAverage P f (move P z (q u))) (ν.prod (unitaryLaw P)) := by
    apply (hc.comp ((continuous_move P).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    obtain ⟨B,hB,h⟩ := move_compact P (isCompact_singleton (x := q u)) hf.isCompact
    exact HasCompactSupport.of_support_subset_isCompact hB fun z hz =>
      h z (q u) (mem_singleton _) (subset_tsupport _ hz)
  simp only [singular, orbital, kpOrbitIntegral, he]
  exact (integral_prod _ hi).symm

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

theorem conjugate_shear_cancel (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ (unitaryLaw P) t.1 + s.coeff * placeMass P μ (unitaryLaw P) t.2 = 0)
    (u : G) (k : U) :
    let g := fun x => (compact P k)⁻¹ * (upper P x * q u) * compact P k
    (∫ x, biAverage P (splitCorr P μ s.first s.common) (g x) ∂ν) +
      s.coeff * (∫ x, biAverage P (splitCorr P μ s.second s.common) (g x) ∂ν) = 0 := by
  simp only [← compact_inv, biAverage_mul, integral_biAverage]
  exact singular_cancel P μ ν (unitaryLaw P) s h u

end Langlands.KazhdanPatterson.KPArchRadial
