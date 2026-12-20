import Langlands.Covering.KazhdanPatterson.KPTraceTriangularReflection
import Langlands.Covering.KazhdanPatterson.KPTraceSpinOrthogonality

/-! # Spin symmetry at a positive diagonal and under unipotent averaging -/

noncomputable section
set_option maxHeartbeats 500000
namespace Langlands.KazhdanPatterson.RealTriangularLift
open Langlands.GeneralLinear Langlands.Hecke Langlands.Analysis
open CliffordAlgebra Langlands.QuadraticForm.CliffordSpinLift
open MeasureTheory MeasureTheory.Measure
open scoped NNReal CompactlySupported

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
local notation "Spin" => (RealCliffordSpin m)
local notation "Q" => (realSpinForm m)
local notation "e" => (fun i => ι Q (Pi.basisFun ℝ (Fin m) i))
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "τ" => (realSpinTrace m)
variable (D : RealTriangularLift m G) (j : RealCliffordSpin m →* G)

/-- Compatibility of the spin inclusion with lifts of coordinate reflections. -/
def HasSpinReflections : Prop :=
  IsCoveringMap D.proj ∧ ∀ (i : Fin m) (s : Spin), ∃ (d : G) (r : Spin),
    D.proj d = realReflectionGL i ∧ d * j s = j r * d ∧
    (unit Q r : CliffordAlgebra Q) = e i * (unit Q s : CliffordAlgebra Q) * e i

/-- Left spin type and conjugation symmetry for rotations and coordinate reflections. -/
structure IsSpinRadial (F : G → ℂ) : Prop where
  spin : HasLeftSpinType j F
  rotate : ∀ (s : Spin) g, F (j s * g) = F (g * j s)
  reflect : ∀ (i : Fin m) (d : G), D.proj d = realReflectionGL i → ∀ g, F (d * g) = F (g * d)

variable {D j} [IsTopologicalGroup G]

theorem IsSpinRadial.diagonal {F : G → ℂ} (h : D.IsSpinRadial j F)
    (hr : D.HasSpinReflections j) (s : Spin) (t : A) :
    F (j s * D.lift (t,1)) = τ s • F (D.lift (t,1)) := by
  have he (i : Fin m) (x : Spin) : ∃ r : Spin,
      (unit Q r : CliffordAlgebra Q) = e i * (unit Q x : CliffordAlgebra Q) * e i ∧
      F (j r * D.lift (t,1)) = F (j x * D.lift (t,1)) := by
    obtain ⟨d,r,hd,hx,hu⟩ := hr.2 i x
    refine ⟨r,hu,?_⟩
    have hf := h.reflect i d hd (j x * D.lift (t,1) * d⁻¹)
    rw [inv_mul_cancel_right, ← mul_assoc, ← mul_assoc, hx, mul_assoc (j r),
      D.lift_reflection hr.1 hd, map_one, ← mul_assoc (j r), mul_inv_cancel_right] at hf
    exact hf
  simpa only [map_one, one_mul] using (h.spin (D.lift (t,1))).eq_trace he s

private theorem cyclic_convolution [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (k : G)
    {F J : G → ℂ} (hf : ∀ g, F (k * g) = F (g * k)) (hh : ∀ g, J (k * g) = J (g * k))
    (g : G) : convolutionIntegral μ F J (k * g) = convolutionIntegral μ F J (g * k) := by
  rw [convolutionIntegral, convolutionIntegral,
    ← integral_mul_left_eq_self (μ := μ) (fun y => F y * J (y⁻¹ * (k * g))) k,
    ← integral_mul_right_eq_self (μ := μ) (fun y => F y * J (y⁻¹ * (g * k))) k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hf, mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_rev, mul_assoc,
    ← mul_assoc y⁻¹, ← mul_assoc k⁻¹, ← hh, mul_inv_cancel_left]

section Powers
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  [μ.IsMulRightInvariant]

theorem IsSpinRadial.convolution {F J : C_c(G, ℂ)} (hf : D.IsSpinRadial j F)
    (hh : D.IsSpinRadial j J) : D.IsSpinRadial j (convolutionIntegral μ F J) where
  spin := hf.spin.convolution μ J.continuous
  rotate s := cyclic_convolution μ _ (hf.rotate s) (hh.rotate s)
  reflect i d hd := cyclic_convolution μ d (hf.reflect i d hd) (hh.reflect i d hd)

theorem IsSpinRadial.powers [LocallyCompactSpace G] [SecondCountableTopology G]
    {F : C_c(G, ℂ)} (h : D.IsSpinRadial j F) (n : ℕ) :
    D.IsSpinRadial j (compactlySupportedMulConvolutionPowers μ F n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact h.convolution μ ih

end Powers

variable [MeasurableSpace (upperUnipotent m ℝ)] [BorelSpace (upperUnipotent m ℝ)]
  (ν : Measure (upperUnipotent m ℝ)) [ν.IsHaarMeasure]

private instance : SecondCountableTopology N :=
  (upperEntryCoordinates m (K := ℝ)).secondCountableTopology

private theorem integrable_translate (D : RealTriangularLift m G) (F : C_c(G, ℂ)) (a : G) (t : A) :
    Integrable (fun u => F (a * D.lift (t,u))) ν := by
  have hc : Continuous (fun u => F (a * D.lift (t,u))) :=
    F.continuous.comp (continuous_const.mul
      (D.continuous_lift.comp (continuous_const.prodMk continuous_id)))
  let p := fun g => (coordinates (D.proj (a⁻¹ * g))).2
  have hp : Continuous p := (continuous_coordinates.comp
    (D.continuous_proj.comp (continuous_const.mul continuous_id))).snd
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (F.hasCompactSupport.isCompact.image hp)
  intro u hu
  refine ⟨a * D.lift (t,u), subset_tsupport F hu, ?_⟩
  simp only [p, inv_mul_cancel_left, D.coordinates_lift]

theorem IsSpinRadial.average_left {F : C_c(G, ℂ)} (h : D.IsSpinRadial j F)
    (hr : D.HasSpinReflections j) (s : Spin) (t : A) :
    D.average ν (fun g => F (j s * g)) t = τ s • D.average ν F t := by
  let H := fun r : Spin => D.average ν (fun g => F (j r * g)) t
  have hH : IsSpinCoefficient H := IsSpinCoefficient.integral
    (f := fun r u => F (j r * D.lift (t,u))) (μ := ν)
    (fun r => integrable_translate ν D F (j r) t) (fun u => h.spin (D.lift (t,u)))
  have he (i : Fin m) (x : Spin) : ∃ r : Spin,
      (unit Q r : CliffordAlgebra Q) = e i * (unit Q x : CliffordAlgebra Q) * e i ∧ H r = H x := by
    obtain ⟨d,r,hd,hx,hu⟩ := hr.2 i x
    exact ⟨r,hu,D.average_reflection ν hr.1 hd F (h.reflect i d hd) hx t⟩
  simpa only [H, map_one, one_mul] using hH.eq_trace he s

theorem IsSpinRadial.average_right {F : C_c(G, ℂ)} (h : D.IsSpinRadial j F)
    (hr : D.HasSpinReflections j) (s : Spin) (t : A) :
    D.average ν (fun g => F (g * j s)) t = τ s • D.average ν F t := by
  simp_rw [← h.rotate s]
  exact h.average_left ν hr s t

end Langlands.KazhdanPatterson.RealTriangularLift
