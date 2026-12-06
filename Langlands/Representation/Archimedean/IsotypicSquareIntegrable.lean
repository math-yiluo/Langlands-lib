import Langlands.Representation.Archimedean.IsotypicMultiplicitySpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod

/-! # Square-integrability tests for a multiplicity space -/

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix

set_option autoImplicit false

namespace Langlands.Archimedean

private theorem memLp_two_prod_mul_iff
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {f : X → ℂ} {g : Y → ℂ} (hf : Measurable f) (hg : Measurable g) :
    MemLp (fun p : X × Y => f p.1 * g p.2) 2 (μ.prod ν) ↔
      (∫⁻ x, ‖‖f x‖ ^ 2‖ₑ ∂μ) * (∫⁻ y, ‖‖g y‖ ^ 2‖ₑ ∂ν) < ∞ := by
  have hfg : Measurable (fun p : X × Y => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have hfgsq : AEStronglyMeasurable (fun p : X × Y => ‖f p.1 * g p.2‖ ^ 2) (μ.prod ν) :=
    (hfg.norm.pow_const 2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hfg.aestronglyMeasurable]
  change (_ ∧ HasFiniteIntegral _ _) ↔ _
  rw [and_iff_right hfgsq, hasFiniteIntegral_iff_enorm]
  have hp (p : X × Y) :
      ‖‖f p.1 * g p.2‖ ^ 2‖ₑ = ‖‖f p.1‖ ^ 2‖ₑ * ‖‖g p.2‖ ^ 2‖ₑ := by
    rw [norm_mul, mul_pow, enorm_mul]
  simp_rw [hp]
  rw [lintegral_prod_mul (f := fun x => ‖‖f x‖ ^ 2‖ₑ) (g := fun y => ‖‖g y‖ ^ 2‖ₑ)
    (by fun_prop) (by fun_prop)]

variable {G A E : Type*} [Group G] [TopologicalSpace G] [Group A] [TopologicalSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (K : Subgroup G) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
  (j : A →* G) (hcomm : ∀ (a : A) (k : K), j a * k = k * j a)

local notation "P" => multiplicitySpace π K τ
set_option quotPrecheck false in
local notation "coord" => (fun (x : P) (i : Fin d) => (x.val : PiLp 2 (fun _ : Fin d => E)) i)

omit [TopologicalSpace G] [TopologicalSpace A] in
private theorem productCoefficient_eq
    (hu : ∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ)
    (hτu : ∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hτi : ∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (x y : P) (a : A) (k : K) (i l : Fin d) :
    (d : ℂ) * ⟪coord x i, π (j a * (k : G)) (coord y l)⟫_ℂ =
      ⟪x, multiplicityAction π K τ j hcomm a y⟫_ℂ * τ k i l := by
  have h := (mem_multiplicitySpace_iff _).mp y.property k l
  rw [map_mul, mul_apply_eq_comp, h, map_sum, inner_sum, Finset.mul_sum]
  simp only [map_smul, inner_smul_right]
  have hterm (m : Fin d) : (d : ℂ) * (τ k m l * ⟪coord x i, π (j a) (coord y m)⟫_ℂ) =
      if i = m then ⟪x, multiplicityAction π K τ j hcomm a y⟫_ℂ * τ k m l else 0 := by
    rw [mul_left_comm, ← multiplicityAction_apply π K τ j hcomm a y m,
      natCast_mul_inner_apply hu hτu hτi x.property (multiplicityAction π K τ j hcomm a y).property]
    split_ifs <;> simp [mul_comm]
  simp [hterm]

variable [MeasurableSpace A] [MeasurableSpace K]
  (μ : Measure A) (ν : Measure K)

/-- Diagonal coordinate coefficients and multiplicity coefficients have the same square-integrability
test for the product measure. A square-integrable multiplicity coefficient also gives
square-integrable product coefficients for every pair of coordinates. -/
def IsotypicCoefficientSquareIntegrabilityStatement : Prop :=
  OpensMeasurableSpace A → OpensMeasurableSpace K → CompactSpace K →
  IsFiniteMeasure ν → ν.IsOpenPosMeasure →
  IsContinuousRepresentation π → Continuous j → Continuous τ →
  (∀ (k : K) (v w : E), ⟪π k v, π k w⟫_ℂ = ⟪v, w⟫_ℂ) →
  (∀ k, τ k ∈ Matrix.unitaryGroup (Fin d) ℂ) →
  (∀ W : Submodule ℂ (Fin d → ℂ), (∀ k, ∀ v ∈ W, τ k *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) →
  ∀ (x y : P) (i : Fin d),
    (MemLp (fun p : A × K => ⟪coord x i, π (j p.1 * (p.2 : G)) (coord y i)⟫_ℂ) 2 (μ.prod ν) ↔
      MemLp (fun a => ⟪x, multiplicityAction π K τ j hcomm a y⟫_ℂ) 2 μ) ∧
    (MemLp (fun a => ⟪x, multiplicityAction π K τ j hcomm a y⟫_ℂ) 2 μ →
      ∀ l m : Fin d,
        MemLp (fun p : A × K => ⟪coord x l, π (j p.1 * (p.2 : G)) (coord y m)⟫_ℂ) 2 (μ.prod ν))

theorem isotypicCoefficientSquareIntegrability :
    IsotypicCoefficientSquareIntegrabilityStatement π K τ j hcomm μ ν := by
  intro hA hK hcompact hfinite hpos hπ hj hτc hu hτu hτi x y i
  let : OpensMeasurableSpace A := hA
  let : OpensMeasurableSpace K := hK
  let : CompactSpace K := hcompact
  let : IsFiniteMeasure ν := hfinite
  let : ν.IsOpenPosMeasure := hpos
  let f : A → ℂ := fun a => ⟪x, multiplicityAction π K τ j hcomm a y⟫_ℂ
  let g (l m : Fin d) : K → ℂ := fun k => τ k l m
  let c (l m : Fin d) : A × K → ℂ := fun p => ⟪coord x l, π (j p.1 * (p.2 : G)) (coord y m)⟫_ℂ
  have hf : Continuous f :=
    continuous_const.inner ((isContinuousRepresentation_multiplicityAction π K τ j hcomm hπ hj).comp
      (continuous_id.prodMk continuous_const))
  have hg (l m : Fin d) : Continuous (g l m) :=
    ((continuous_apply m).comp ((continuous_apply l).comp hτc))
  have hgfin (l m : Fin d) : (∫⁻ k, ‖‖g l m k‖ ^ 2‖ₑ ∂ν) < ∞ := by
    have hcont : Continuous fun k => ‖g l m k‖ ^ 2 := (hg l m).norm.pow 2
    exact hasFiniteIntegral_iff_enorm.mp
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2
  have hg0 : (∫⁻ k, ‖‖g i i k‖ ^ 2‖ₑ ∂ν) ≠ 0 := by
    intro hz
    have hmeas : Measurable fun k => ‖‖g i i k‖ ^ 2‖ₑ := by fun_prop
    have hzero : g i i =ᵐ[ν] 0 := by
      filter_upwards [lintegral_eq_zero_iff hmeas |>.mp hz] with k hk
      simpa using hk
    have hone := congrFun (ν.eq_of_ae_eq hzero (hg i i) continuous_const) 1
    simp [g] at hone
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.isLt))
  have hc (l m : Fin d) :
      MemLp (c l m) 2 (μ.prod ν) ↔ MemLp (fun p : A × K => f p.1 * g l m p.2) 2 (μ.prod ν) := by
    have heq : (fun p : A × K => (d : ℂ) * c l m p) = fun p => f p.1 * g l m p.2 :=
      funext fun p => productCoefficient_eq π K τ j hcomm hu hτu hτi x y p.1 p.2 l m
    rw [← heq]
    refine ⟨fun h => h.const_mul d, fun h => ?_⟩
    simpa only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] using h.const_mul (d : ℂ)⁻¹
  have hfLp : MemLp f 2 μ ↔ (∫⁻ a, ‖‖f a‖ ^ 2‖ₑ ∂μ) < ∞ := by
    have hfsq : AEStronglyMeasurable (fun a => ‖f a‖ ^ 2) μ :=
      (hf.norm.pow 2).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
    change (_ ∧ HasFiniteIntegral _ _) ↔ _
    rw [and_iff_right hfsq, hasFiniteIntegral_iff_enorm]
  have hforward (hfmem : MemLp f 2 μ) (l m : Fin d) : MemLp (c l m) 2 (μ.prod ν) :=
    (hc l m).mpr ((memLp_two_prod_mul_iff hf.measurable (hg l m).measurable).mpr
      (ENNReal.mul_lt_top (hfLp.mp hfmem) (hgfin l m)))
  refine ⟨⟨fun h => hfLp.mpr ?_, fun h => hforward h i i⟩, hforward⟩
  have hfin := (memLp_two_prod_mul_iff hf.measurable (hg i i).measurable).mp ((hc i i).mp h)
  by_contra! htop
  rw [eq_top_iff.mpr htop, ENNReal.top_mul hg0] at hfin
  exact lt_irrefl ∞ hfin

end Langlands.Archimedean
