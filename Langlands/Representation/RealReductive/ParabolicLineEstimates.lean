import Langlands.Representation.RealReductive.ParabolicFamilyConstantTermStatement
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.SphericalXiWeightTranslation
import Langlands.Representation.RealReductive.CartanLengthGeometry

/-! # Estimates for nilradical integrals along an affine split line -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Langlands.LinearLieGroup

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {d : R.IwasawaCoordinates}

namespace RealReductiveGroup

/-- The nonnegative real majorant used in the order-zero estimates. -/
def xiDecayWeight (d : R.IwasawaCoordinates) (r : ℝ) (g : G) : ℝ :=
  sphericalXi d g * (1 + R.cartanLength g) ^ (-r)

theorem xiDecayWeight_nonneg (r : ℝ) (g : G) : 0 ≤ xiDecayWeight d r g :=
  mul_nonneg (sphericalXi_pos d g).le
    (Real.rpow_nonneg (add_nonneg zero_le_one (R.cartanLength_nonneg g)) _)

theorem RapidXiDecay.bound {f : R.zeroGroup → ℂ} (hf : RapidXiDecay d f) (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : R.zeroGroup, ‖f g‖ ≤ B * xiDecayWeight d s g := by
  obtain ⟨B,hB,h⟩ := hf (max 0 s) (le_max_left _ _)
  refine ⟨B,hB,fun g => (h g).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (sphericalXi_pos d _).le
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (R.cartanLength_nonneg _))
    (neg_le_neg (le_max_right _ _))

/-- Uniform domination after left and right translations in compact sets. -/
theorem RapidXiDecay.compact_bound {f : R.zeroGroup → ℂ} (hf : RapidXiDecay d f)
    (hI : R.IsInnerType) (s : ℝ) {S T : Set G} (hS : IsCompact S) (hT : IsCompact T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (g x : R.zeroGroup) {a b : G}, a ∈ S → b ∈ T →
      (x : G) = a * (g : G) * b → ‖f x‖ ≤ B * xiDecayWeight d s g := by
  let r := max 0 s
  obtain ⟨B,hB,h⟩ := hf.bound r
  obtain ⟨C,hC,hc⟩ := hasCompactTranslateBounds_sphericalWeight hI d
    (show 0 ≤ r from le_max_left _ _) hS hT
  refine ⟨B*C,mul_nonneg hB (zero_le_one.trans hC),fun g x a b ha hb hx => ?_⟩
  rw [mul_assoc]
  refine (h x).trans (mul_le_mul_of_nonneg_left ?_ hB)
  rw [hx]
  apply (hc ha hb g).1.trans
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hC)
  apply mul_le_mul_of_nonneg_left _ (sphericalXi_pos d _).le
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (R.cartanLength_nonneg _))
    (neg_le_neg (le_max_right _ _))

end RealReductiveGroup

namespace ParabolicPair

variable (P : ParabolicPair R)

theorem continuous_nilradicalTranslate (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) :
    Continuous (P.nilradicalTranslate m Y) :=
  ((continuous_subtype_val.subtype_mk _).mul continuous_const).mul continuous_const

theorem tendsto_cartanLength_splitZeroExp (Y H : P.splitZeroPart) (hH : H ≠ 0)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => R.cartanLength ((P.splitZeroExp (Y + t • H) : R.zeroGroup) : G))
      l atTop := by
  let i := (P.splitPart.inclusion P.splitPart_le).codRestrict R.pSpace
    (fun X => R.mem_pSpace.mpr (P.dagger_eq X X.property))
  let L := (Module.finBasis ℝ P.splitZeroPart).equivFun
  let e := ((i.comp P.splitZeroPart.subtype).comp L.symm.toLinearMap).toContinuousLinearMap
  have he : Function.Injective e := by
    intro x y heq
    apply L.symm.injective
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.pSpace => ((z : R.lieAlgebra) : 𝔸)) heq))
  obtain ⟨C, hC, h⟩ := R.exists_norm_le_mul_cartanLength_exp e he
  have hLH : L H ≠ 0 := (map_ne_zero_iff L L.injective).mpr hH
  have hlen (Z : P.splitZeroPart) :
      ‖L Z‖ ≤ C * R.cartanLength ((P.splitZeroExp Z : R.zeroGroup) : G) := by
    have heZ : R.exp (e (L Z) : R.lieAlgebra) = ((P.splitZeroExp Z : R.zeroGroup) : G) := by
      rw [P.coe_splitZeroExp]
      congr 1
      exact Subtype.ext (congrArg (fun X : P.splitZeroPart => ((X : P.splitPart) : 𝔸))
        (L.symm_apply_apply Z))
    simpa only [heZ] using h (L Z)
  apply Tendsto.atTop_of_const_mul₀ hC
  refine tendsto_atTop_mono (f := fun t : ℝ => |t| * ‖L H‖ + -‖L Y‖) (fun t => ?_)
    (tendsto_atTop_add_const_right l _ (hl.atTop_mul_const (norm_pos_iff.mpr hLH)))
  apply le_trans _ (hlen (Y + t • H))
  rw [map_add, map_smul]
  have hnorm := norm_sub_le (L Y + t • L H) (L Y)
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hnorm
  linarith

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
  (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]

/-- A single integrable weight with a normalized bound of order minus one. -/
theorem exists_integrable_line_weight (hXi : ConstantTermXiEstimateStatement.{u,v})
    (d : R.IwasawaCoordinates) (m : P.leviGroup.zeroGroup) :
    ∃ s C : ℝ, ∀ Y : P.splitZeroPart,
      Integrable (fun n => xiDecayWeight d s (P.nilradicalTranslate m Y n)) μN ∧
      Real.exp (-P.rho Y) * (∫ n, xiDecayWeight d s (P.nilradicalTranslate m Y n) ∂μN) ≤
        C * (1 + R.cartanLength ((P.splitZeroExp Y : R.zeroGroup) : G))⁻¹ := by
  obtain ⟨dL⟩ := P.leviGroup.nonempty_iwasawaCoordinates
  obtain ⟨s,C,h⟩ := hXi 𝔸 G R P d dL μN 1 zero_le_one
  refine ⟨s, C * sphericalXi dL (m : P.leviSubgroup) *
    (1 + P.leviGroup.cartanLength (m : P.leviSubgroup)) ^ (-(1 : ℝ)), fun Y => ⟨(h m Y).1, ?_⟩⟩
  rw [← Real.rpow_neg_one]
  exact (h m Y).2

theorem integrable_nilradicalTranslate_of_rapidXiDecay (hXi : ConstantTermXiEstimateStatement.{u,v})
    {f : R.zeroGroup → ℂ} (hf : Continuous f) (hb : RapidXiDecay d f)
    (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart) :
    Integrable (fun n => f (P.nilradicalTranslate m Y n)) μN := by
  obtain ⟨s, _, hs⟩ := P.exists_integrable_line_weight μN hXi d m
  obtain ⟨B, _, hB⟩ := hb.bound s
  exact ((hs Y).1.const_mul B).mono'
    (hf.comp (P.continuous_nilradicalTranslate m Y)).aestronglyMeasurable
    (Eventually.of_forall fun _ => hB _)

theorem tendsto_normalized_nilradicalIntegral (hXi : ConstantTermXiEstimateStatement.{u,v})
    {f : R.zeroGroup → ℂ} (hb : RapidXiDecay d f)
    (m : P.leviGroup.zeroGroup) (Y H : P.splitZeroPart) (hH : H ≠ 0)
    {l : Filter ℝ} (hl : Tendsto (fun t : ℝ => |t|) l atTop) :
    Tendsto (fun t : ℝ => (Real.exp (-P.rho (Y + t • H : P.splitZeroPart)) : ℂ) *
      ∫ n, f (P.nilradicalTranslate m (Y + t • H) n) ∂μN) l (𝓝 0) := by
  obtain ⟨s, C, hs⟩ := P.exists_integrable_line_weight μN hXi d m
  obtain ⟨B, hB, h⟩ := hb.bound s
  have hlim := (tendsto_atTop_add_const_left l 1
    (P.tendsto_cartanLength_splitZeroExp Y H hH hl)).inv_tendsto_atTop
  refine squeeze_zero_norm (fun t => ?_) (by
    simpa only [mul_zero] using (hlim.const_mul C).const_mul B)
  let Z := Y + t • H
  let w (n : P.nilradicalSubgroup) := xiDecayWeight d s (P.nilradicalTranslate m Z n)
  have hi : Integrable w μN := (hs Z).1
  have hn : ‖∫ n, f (P.nilradicalTranslate m Z n) ∂μN‖ ≤ B * ∫ n, w n ∂μN := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hi.const_mul B) (Eventually.of_forall fun _ => h _)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hs Z).2 hB

end ParabolicPair

end Langlands.RealReductive
