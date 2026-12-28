import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRayDilation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanVectorVolume

/-! # Unit volume on a single split wall by positive dilation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open scoped NNReal

namespace ArchimedeanFactors.WallSpectrum

/-- Reciprocal of the quotient scale in real dimension one, reciprocal square
root in real dimension two. The value at zero is unused on split walls. -/
def unitDilation (q : ℝ≥0) : WallSpectrum → ℝˣ
  | ⟨[(_, .complex _ _ _ _)]⟩ =>
    if h : 0 < (q : ℝ) then Units.mk0 (Real.sqrt (q : ℝ))⁻¹
      (inv_ne_zero (Real.sqrt_pos.mpr h).ne') else 1
  | _ => if h : 0 < (q : ℝ) then Units.mk0 (q : ℝ)⁻¹ (inv_ne_zero h.ne') else 1

end ArchimedeanFactors.WallSpectrum

namespace SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel Module

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

namespace SplitWall

private theorem scale_length {c r q : ℝ} (hq : 0 < q) (hr : r ≠ 0) (x : ℝ)
    (he : q = c * |x| / r) : c * |q⁻¹ • x| = ((1 : ℝ≥0) : ℝ) * r := by
  rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hq), mul_left_comm,
    ← (eq_div_iff hr).mp he, inv_mul_cancel_left₀ hq.ne', NNReal.coe_one, one_mul]

private theorem scale_area {c r q : ℝ} (hq : 0 < q) (hr : r ≠ 0) (x y : ℂ)
    (he : q = c * 2 * OppositeImages.unsignedArea x y / r ^ 2) :
    c * 2 * OppositeImages.unsignedArea ((Real.sqrt q)⁻¹ • x) ((Real.sqrt q)⁻¹ • y) =
      ((1 : ℝ≥0) : ℝ) * r ^ 2 := by
  have h (a : ℝ) : OppositeImages.unsignedArea (a • x) (a • y) =
      a ^ 2 * OppositeImages.unsignedArea x y := by
    simp only [OppositeImages.unsignedArea, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    rw [show a * x.re * (a * y.im) - a * y.re * (a * x.im) =
      a ^ 2 * (x.re * y.im - y.re * x.im) by ring, abs_mul, abs_of_nonneg (sq_nonneg a)]
  rw [h, inv_pow, Real.sq_sqrt hq.le, mul_left_comm, ← (eq_div_iff (pow_ne_zero 2 hr)).mp he,
    inv_mul_cancel_left₀ hq.ne', NNReal.coe_one, one_mul]

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {w : WeylLift P T} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ω : Dual ℂ σ.Space} {a j : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum}
  {H : P.splitPart} {q : ℝ≥0} (s : SplitWall R χ w σ ω a j η L H q)

include s

theorem positive [IsFiniteMeasureOnCompacts η] (hη : w.MeasureLaw η) (hn : η ≠ 0) : 0 < q := by
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ _ η =>
    let μ := realScaledMeasure c hc
    have := p.finite_quotientMeasure μ hw
    have := w.finite_ambientMeasure (p.quotientMeasure μ w)
    exact (w.ambient.quotientScale_spec (w.ambientMeasure (p.quotientMeasure μ w)) η
      (w.measureLaw_ambientMeasure _ (p.law μ hw)) (p.ambient_nonzero μ w) hη hn).1
  | @complex P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ _ η =>
    let μ := complexScaledMeasure c hc
    have := p.finite_quotientMeasure μ hw
    have := w.finite_ambientMeasure (p.quotientMeasure μ w)
    exact (w.ambient.quotientScale_spec (w.ambientMeasure (p.quotientMeasure μ w)) η
      (w.measureLaw_ambientMeasure _ (p.law μ hw)) (p.ambient_nonzero μ w) hη hn).1

set_option maxHeartbeats 1800000 in
theorem dilate_unit {B : RootBases S} {r : ℝ≥0} (hr : r ≠ 0) (hq : 0 < q)
    (b : WeylLift S T) (hb : b.rep ∈ R.maximalCompact) (hk : w.rep ∈ R.maximalCompact)
    (hη : η = B.rootVolume r b w) {α : Dual ℝ S.splitPart}
    (he : w.reverseSpace.map (R.ad b.rep⁻¹) = S.raySpace α) {f : Dual ℝ S.splitPart → ℝˣ}
    (hf : f α = L.unitDilation q) :
    (B.dilate f).VectorVolume r (S.raySpace α) (b.targetUpper w) (b.targetLower w) 1 L := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    let x := p.basisParam B b cells.minimal hw (finrank_self ℝ) 0
    refine ⟨_, p.targetChart_images b cells.minimal hw, SplitRadical.targetChart_compact b hw hb hk,
      (f α : ℝ) • x, p.dilate_mem B f b cells.minimal hw he (finrank_self ℝ) 0, ?_⟩
    rw [hf]
    simp only [WallSpectrum.unitDilation, dite_eq_left hq', Units.val_mk0]
    exact scale_length hq' hr' x (p.real_scale B b cells.minimal hw c hc hr)
  | @complex P Q w σ ℓ ι _ _ p hw _ _ _ _ _ _ _ c hc _ _ cells η =>
    subst η
    let z := p.basisParam B b cells.minimal hw Complex.finrank_real_complex
    have hm := p.dilate_mem B f b cells.minimal hw he Complex.finrank_real_complex
    refine ⟨_, p.targetChart_images b cells.minimal hw, SplitRadical.targetChart_compact b hw hb hk,
      (f α : ℝ) • z 0, (f α : ℝ) • z 1, hm 0, hm 1, ?_, ?_⟩
    · exact (smul_right_injective ℂ (f α).ne_zero).ne
        ((p.basisParam_injective B b cells.minimal hw Complex.finrank_real_complex).ne zero_ne_one)
    · rw [hf]
      simp only [WallSpectrum.unitDilation, dite_eq_left hq', Units.val_mk0]
      exact scale_area hq' hr' (z 0) (z 1) (p.complex_scale B b cells.minimal hw c hc hr)

end SplitWall

namespace RootSpectrum

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space} {α : Dual ℝ S.splitPart}

theorem RealizedAt.dilate_unit (s : D.RealizedAt q B r σ cells χ ω α) (hr : r ≠ 0)
    {f : Dual ℝ S.splitPart → ℝˣ} (hf : f (-α) = (D.blocks α).unitDilation (q α)) :
    (B.dilate f).VectorVolume r (S.raySpace (-α)) (S.rayExp (-α)) (S.rayExp α) 1 (D.blocks α) := by
  obtain ⟨l,n,ha,he,wall⟩ := s
  obtain ⟨hu,hl⟩ := l.lift.target_rays n.lift ha he
  have := B.finite r l.lift n.lift hr
  have hq := wall.positive (B.measureLaw r l.lift n.lift hr) (B.nonzero r l.lift n.lift hr)
  rw [← hu, ← hl]
  exact wall.dilate_unit hr hq n.lift n.compact (ratio_compact l n) rfl
    (l.lift.raySpace_cross_neg n.lift ha he) hf

end RootSpectrum
end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
