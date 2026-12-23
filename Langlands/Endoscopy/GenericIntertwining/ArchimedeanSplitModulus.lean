import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitWeight
import Langlands.Representation.RealReductive.NilradicalConjugationHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The half sum of roots on a split diagonal by Haar scaling -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G}

/-- A rank one parabolic whose full nilradical has the given upper root coordinate. -/
structure SplitRadical (ι : SL2.G F →ₜ* G) (P : ParabolicPair R) extends SplitIwasawa ι P where
  coord : F ≃ₜ P.nilradicalSubgroup
  coe_coord : ∀ x, (coord x : G) = ι (sl2Upper x)

namespace SplitRadical

variable (p : SplitRadical ι P)

theorem add (x y : F) : p.coord (x + y) = p.coord x * p.coord y := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, p.coe_coord, p.coe_coord, p.coe_coord, SL2.sl2Upper_add, map_mul]

theorem dilate (x : F) :
    P.nilradicalConj (P.splitPartExp p.H) (p.coord x) = p.coord (Real.exp 2 • x) := by
  have h := p.diagonal 1
  rw [one_smul] at h
  have he : ((splitScale F 1 : F) ^ 2 * x) = Real.exp 2 • x := by
    change (↑(Real.exp 1) : F) ^ 2 * x = _
    rw [RCLike.real_smul_eq_coe_mul, ← RCLike.ofReal_pow, sq, ← Real.exp_add, one_add_one_eq_two]
  apply Subtype.ext
  change (P.splitPartExp p.H : G) * (p.coord x : G) * (P.splitPartExp p.H : G)⁻¹ = _
  rw [← h, p.coe_coord, ← map_mul, SL2.root_action, map_mul, mul_inv_cancel_right, he,
    p.coe_coord]

variable [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- The Haar normalization transported from the additive root space. -/
def measure (μ : AdditiveHaarMeasure F) : Measure P.nilradicalSubgroup :=
  μ.measure.map p.coord

instance haar (μ : AdditiveHaarMeasure F) : (p.measure μ).IsHaarMeasure where
  toIsOpenPosMeasure := p.coord.continuous.isOpenPosMeasure_map p.coord.surjective
  lt_top_of_isCompact := by
    intro K hK
    let := R.t2Space
    rw [measure, Measure.map_apply p.coord.measurable hK.measurableSet]
    exact (p.coord.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  map_mul_left_eq_self := by
    intro g
    obtain ⟨x, rfl⟩ := p.coord.surjective g
    have he : (p.coord x * ·) ∘ p.coord = p.coord ∘ (x + ·) := funext fun y => (p.add x y).symm
    have hm : Measurable (fun n => p.coord x * n) :=
      (continuous_const.mul continuous_id).measurable
    have ha : Measurable (fun y => x + y) := (continuous_const.add continuous_id).measurable
    rw [measure, Measure.map_map hm p.coord.measurable,
      he, ← Measure.map_map p.coord.measurable ha,
      map_add_left_eq_self]

theorem integral (μ : AdditiveHaarMeasure F) (f : P.nilradicalSubgroup → ℝ) :
    ∫ n, f n ∂p.measure μ = ∫ x, f (p.coord x) ∂μ.measure :=
  integral_map_equiv p.coord.toMeasurableEquiv f

theorem scalar (μ : AdditiveHaarMeasure F) (f : P.nilradicalSubgroup → ℝ) :
    Real.exp (-(2 * P.rho p.H)) * (∫ n, f n ∂p.measure μ) =
      (Real.exp 2 ^ Module.finrank ℝ F)⁻¹ * (∫ n, f n ∂p.measure μ) := by
  rw [← smul_eq_mul, ← P.integral_nilradicalConj_splitPartExp, p.integral, p.integral]
  simp_rw [p.dilate]
  exact Measure.integral_comp_smul_of_nonneg μ.measure (fun x => f (p.coord x))
    (Real.exp 2) (hR := (Real.exp_pos _).le)

/-- Comparing the conjugation modulus on an open set of finite positive mass fixes
both the normalization and its dependence on the real dimension of the field. -/
theorem rho (μ : AdditiveHaarMeasure F) : P.rho p.H = Module.finrank ℝ F := by
  have := R.locallyCompactSpace
  have : LocallyCompactSpace P.nilradicalSubgroup := P.isClosed_nilradicalSubgroup.locallyCompactSpace
  obtain ⟨s, hs, ho, hf⟩ := (p.measure μ).exists_isOpen_measure_lt_top 1
  have hp : 0 < (p.measure μ).real s := ENNReal.toReal_pos (ho.measure_ne_zero _ ⟨1, hs⟩) hf.ne
  have he := p.scalar μ (s.indicator 1)
  rw [integral_indicator_one ho.measurableSet, ← Real.exp_nat_mul, ← Real.exp_neg] at he
  have hh := Real.exp_injective (mul_right_cancel₀ hp.ne' he)
  linarith

theorem weight (μ : AdditiveHaarMeasure F) {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
    {ν : P.ComplexDual} {ℓ : σ.Space →L[ℂ] ℂ} {η : Fˣ → ℂˣ} {m : ℕ} {s v₀ : ℂ}
    (b : SplitCompact ι σ ℓ η) (hr : SplitRadial η m v₀) (hm : Module.finrank ℝ F = m)
    (hν : ν p.H = (m : ℂ) * (s + v₀)) : SplitWeight ι σ ν ℓ m η s :=
  p.toSplitIwasawa.weight b hr ((p.rho μ).trans (congrArg Nat.cast hm)) hν

end SplitRadical
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
