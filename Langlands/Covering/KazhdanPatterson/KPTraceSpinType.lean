import Langlands.Covering.KazhdanPatterson.KPTraceSpinBasis
import Langlands.Analysis.SphericalConvolutionPowers

/-! # Spin coefficients under integration and convolution -/

noncomputable section
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson
open CliffordAlgebra Finset MeasureTheory
open Langlands.QuadraticForm (cliffordOrthogonalBasis cliffordOrthogonalBasis_apply)
open Langlands.QuadraticForm.CliffordSpinLift (unit involute_unit)
open Langlands.Analysis Langlands.Hecke
open scoped CompactlySupported

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {m : ℕ}
local notation "Q" => (realSpinForm m)
local notation "A" => (CliffordAlgebra Q)
local notation "Spin" => (RealCliffordSpin m)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))
local notation "b" => (realSpinBasis m)
local notation "τ" => (realSpinTrace m)

/-- A scalar coefficient on the spin group, expressed in the even Clifford coordinates. -/
def IsSpinCoefficient (H : Spin → ℂ) : Prop :=
  ∀ s, H s = ∑ S : RealSpinIndex m, τ (s * b S) • H (b S)⁻¹

variable {H : RealCliffordSpin m → ℂ}

theorem IsSpinCoefficient.of_trace (x : Spin) (c : ℂ) :
    IsSpinCoefficient (fun s => τ (s * x) • c) := by
  intro s
  simp only [← mul_smul, ← Finset.sum_smul, sum_realSpinTrace_basis]

theorem IsSpinCoefficient.mul_const (h : IsSpinCoefficient H) (c : ℂ) :
    IsSpinCoefficient (fun s => H s * c) := by
  intro s
  dsimp only
  rw [h s, Finset.sum_mul]
  simp only [smul_mul_assoc]

theorem IsSpinCoefficient.integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : Spin → X → ℂ} (hi : ∀ s, Integrable (f s) μ)
    (h : ∀ x, IsSpinCoefficient (fun s => f s x)) :
    IsSpinCoefficient (fun s => ∫ x, f s x ∂μ) := by
  intro s
  have he (x : X) : f s x = ∑ S : RealSpinIndex m, τ (s * b S) • f (b S)⁻¹ x := h x s
  simp_rw [he]
  rw [integral_finsetSum _ (f := fun S x => τ (s * b S) • f (b S)⁻¹ x)
    (fun S _ => (hi (b S)⁻¹).smul (τ (s * b S)))]
  simp only [integral_smul]

theorem IsSpinCoefficient.smul_of_unit (h : IsSpinCoefficient H) {s t : Spin} {c : ℝ}
    (he : (unit Q s : A) = c • (unit Q t : A)) : H s = c • H t := by
  rw [h s, h t, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [realSpinTrace, map_mul, Units.val_mul, he, smul_mul_assoc, map_smul,
    smul_eq_mul, mul_smul]

theorem realSpinBasis_inv_unit (S : RealSpinIndex m) : (unit Q (b S)⁻¹ : A) = E S.val := by
  rw [map_inv, ← realSpinUnit_reverse, realSpinBasis_unit]
  simp

private theorem realSpinBasis_flip (S : RealSpinIndex m) (i : Fin m) (hi : i ∈ S.val) :
    e i * (unit Q (b S)⁻¹ : A) * e i = (-1 : ℝ) • (unit Q (b S)⁻¹ : A) := by
  apply (E).repr.injective
  ext T
  change (E).coord T _ = (E).coord T _
  rw [← involute_unit Q (b S)⁻¹, realCliffordScalar_reflect_coord, involute_unit,
    realSpinBasis_inv_unit, map_smul]
  by_cases h : T = S.val
  · subst T; simp [hi]
  · simp [Module.Basis.coord_apply, h]

/-- Reflection symmetry forces a spin coefficient to be a multiple of the normalized trace. -/
theorem IsSpinCoefficient.eq_trace (h : IsSpinCoefficient H)
    (hflip : ∀ (i : Fin m) (s : Spin), ∃ t : Spin,
      (unit Q t : A) = e i * (unit Q s : A) * e i ∧ H t = H s) (s : Spin) :
    H s = τ s • H 1 := by
  let O : RealSpinIndex m := ⟨∅, by simp⟩
  have ho : (unit Q (b O)⁻¹ : A) = 1 := by
    rw [realSpinBasis_inv_unit]
    simp [O, cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  have hb : (unit Q (b O) : A) = 1 := by
    rw [realSpinBasis_unit]
    simp [O, cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
  have h₁ : H (b O)⁻¹ = H 1 := by
    simpa using h.smul_of_unit (s := (b O)⁻¹) (t := 1) (c := 1) (by rw [ho, one_smul, map_one, Units.val_one])
  rw [h s, Finset.sum_eq_single O]
  · simp [h₁, realSpinTrace, hb]
  · intro S _ hS
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr
      (show S.val ≠ ∅ from fun hE => hS (Subtype.ext hE))
    obtain ⟨t, ht, hh⟩ := hflip i (b S)⁻¹
    rw [realSpinBasis_flip S i hi] at ht
    have hz := h.smul_of_unit ht
    rw [hh, neg_one_smul] at hz
    have hz' : H (b S)⁻¹ = 0 := by
      apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
      rw [two_mul, mul_zero, ← sub_neg_eq_add, ← hz, sub_self]
    rw [hz', smul_zero]
  · simp

section Group
variable {G : Type*} [Group G] (j : RealCliffordSpin m →* G)

/-- Each orbit of left spin translations is a spin coefficient. -/
def HasLeftSpinType (F : G → ℂ) : Prop := ∀ g, IsSpinCoefficient (fun s => F (j s * g))

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

omit [IsFiniteMeasureOnCompacts μ] in
private theorem convolutionIntegral_spin_left (F H : G → ℂ) (g : G) (s : Spin) :
    convolutionIntegral μ F H (j s * g) = ∫ y, F (j s * y) * H (y⁻¹ * g) ∂μ := by
  rw [convolutionIntegral, ← integral_mul_left_eq_self
    (fun y => F y * H (y⁻¹ * (j s * g))) (j s)]
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

variable {j}

theorem HasLeftSpinType.convolution {F : C_c(G, ℂ)} (h : HasLeftSpinType j F)
    {H : G → ℂ} (hc : Continuous H) : HasLeftSpinType j (convolutionIntegral μ F H) := by
  intro g
  simp only [convolutionIntegral_spin_left]
  refine IsSpinCoefficient.integral (f := fun s y => F (j s * y) * H (y⁻¹ * g))
    (fun s => ?_) (fun y => (h y).mul_const _)
  have hi := (measurePreserving_mul_left μ (j s)).integrable_comp_of_integrable
    (integrable_compactlySupportedMulConvolution_integrand μ F hc (j s * g))
  simpa only [Function.comp_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left] using hi

variable [LocallyCompactSpace G] [SecondCountableTopology G]

theorem HasLeftSpinType.powers {F : C_c(G, ℂ)} (h : HasLeftSpinType j F) (n : ℕ) :
    HasLeftSpinType j (compactlySupportedMulConvolutionPowers μ F n) := by
  cases n with
  | zero => exact h
  | succ n => exact h.convolution μ (compactlySupportedMulConvolutionPowers μ F n).continuous

end Group
end Langlands.KazhdanPatterson
