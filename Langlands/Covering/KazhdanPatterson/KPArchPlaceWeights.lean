import Langlands.Covering.KazhdanPatterson.KPArchPlaceSwap

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Classical ComplexConjugate Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson.KPArchRadial

open Langlands.Global Langlands.Global.ArchimedeanGL

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜)
  [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
  (μ : Measure (InfiniteAdelicGL K 2)) [μ.IsHaarMeasure]

local notation "G" => InfiniteAdelicGL K 2
local notation "U" => Matrix.unitaryGroup (Fin 2) 𝕜
local notation "p" => KPArchFactors.p (factors P)
local notation "q" => KPArchFactors.q (factors P)
local notation "B" => kpHeightSection (compact P) (H P)

/-- The height transform with an independent weight on the complement. -/
def weightedTransform (α : KPArchBump K 2) (b : G → ℂ) (x : U × ℝ) : ℂ :=
  ∫ g, (α.val.val.val (p g) * B x (p g)) * b (q g) ∂μ

/-- The normalizing scalar for replacing a complementary bump by a weight. -/
def weightRatio (β : KPArchBump K 2) (b : G → ℂ) : ℂ :=
  (∫ g, β.val.val.val (p g) * b (q g) ∂μ) / ((factors P).bump β β).mass μ

omit [BorelSpace (InfiniteAdelicGL K 2)] [μ.IsHaarMeasure] in
theorem weightedTransform_bump (α β : KPArchBump K 2) (x : U × ℝ) :
    weightedTransform P μ α β.val.val.val x =
      kpArchTransform μ B ((factors P).bump α β).val x := by
  apply integral_congr_ae
  filter_upwards with g
  change (α.val.val.val (p g) * B x (p g)) * β.val.val.val (q g) =
    α.val.val.val (p g) * β.val.val.val (q g) * B x g
  have h : B x g = B x (p g) := by unfold kpHeightSection; rw [H_first]
  rw [h, mul_right_comm]

theorem weightedTransform_eq (α β : KPArchBump K 2) (b : G → ℂ) (x : U × ℝ) :
    weightedTransform P μ α b x =
      kpArchTransform μ B ((factors P).bump α β).val x * weightRatio P μ β b := by
  have hpos := ((factors P).bump β β).mass_pos μ
  have hne : (((factors P).bump β β).mass μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have he : (((factors P).bump β β).mass μ : ℂ) =
      ∫ g, β.val.val.val (p g) * β.val.val.val (q g) ∂μ := by
    rw [KPArchBump.mass, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with g
    exact (((factors P).bump β β).property.1 g).symm
  rw [← weightedTransform_bump, weightRatio, ← mul_div_assoc, eq_div_iff hne, he]
  exact integral_exchange P μ (fun g => α.val.val.val g * B x g) b β.val.val.val β.val.val.val

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
  (ρ : Measure (Matrix.unitaryGroup (Fin 2) 𝕜)) [IsProbabilityMeasure ρ]

/-- The product of two transforms of the same first bump, with independently
chosen complementary weights and conjugation on the left. -/
def weightedPair (α : KPArchBump K 2) (b d : G → ℂ) (x : U × ℝ) : ℂ :=
  conj (weightedTransform P μ α b x) * weightedTransform P μ α d x

omit [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] in
private theorem weightedPair_eq (α β : KPArchBump K 2) (b d : G → ℂ) :
    weightedPair P μ α b d = fun x =>
      ((‖kpArchTransform μ B ((factors P).bump α β).val x‖ ^ 2 : ℝ) : ℂ) *
        (conj (weightRatio P μ β b) * weightRatio P μ β d) := by
  funext x
  unfold weightedPair
  rw [weightedTransform_eq P μ α β b, weightedTransform_eq P μ α β d, map_mul,
    Complex.ofReal_pow, ← Complex.conj_mul']
  ring

theorem integrable_weightedPair (α : KPArchBump K 2) (b d : G → ℂ) :
    Integrable (weightedPair P μ α b d) (ρ.prod volume) := by
  rw [weightedPair_eq P μ α α]
  have hi := (kpHeightSection_plancherel μ (compact P) (H P) (diagonal P) ρ
    (continuous_compact P) (continuous_H P) (continuous_diagonal P) (H_diagonal P)
    ((factors P).bump α α).val).1
  exact hi.ofReal.mul_const _

omit [IsProbabilityMeasure ρ] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] in
theorem integral_weightedPair (α β : KPArchBump K 2) (b d : G → ℂ) :
    (∫ x, weightedPair P μ α b d x ∂ρ.prod volume) =
      placeMass P μ ρ ((factors P).bump α β).val *
        (conj (weightRatio P μ β b) * weightRatio P μ β d) := by
  rw [weightedPair_eq P μ α β, integral_mul_const, integral_complex_ofReal]
  rfl

/-- A single cancellation with common complementary bump works simultaneously
for all pairs of complementary weights. -/
theorem integral_weightedPair_cancel (s : KPSplitPair K)
    (h : let t := s.tests K (factors P)
         placeMass P μ ρ t.1 + s.coeff * placeMass P μ ρ t.2 = 0) (b d : G → ℂ) :
    (∫ x, weightedPair P μ s.first b d x + s.coeff * weightedPair P μ s.second b d x
      ∂ρ.prod volume) = 0 := by
  rw [integral_add (integrable_weightedPair P μ ρ _ _ _)
    ((integrable_weightedPair P μ ρ _ _ _).const_mul _), integral_const_mul,
    integral_weightedPair P μ ρ s.first s.common, integral_weightedPair P μ ρ s.second s.common,
    ← mul_assoc s.coeff, ← add_mul]
  exact mul_eq_zero_of_left h _

end Langlands.KazhdanPatterson.KPArchRadial
