import Langlands.Shimura.Unitary.HarrisCompactPlaceAction
import Langlands.Shimura.Unitary.HarrisBallDiscreteSeries
import Langlands.Shimura.Unitary.HarrisBallHarishChandraModule
import Langlands.Representation.GLHighestWeight.PlaceScalar

/-! # The ball discrete series tensored with a compact-place factor

See the paired Markdown.
-/

noncomputable section

open Matrix MeasureTheory Langlands.Representation.GLHighestWeight Langlands.Archimedean
open scoped InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Restriction to a set of places -/

section Restrict

variable {n : ℕ} {I : Type*} [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup n I d

/-- The element of the norm-one group with the coordinates of `g` at the places in `p` and
the identity at the other places. -/
def harrisUnitaryRestrict (p : I → Prop) [DecidablePred p] : G →* G where
  toFun g := ⟨⟨fun i => if p i then g.val.val i else 1, fun i => if p i then g.val.inv i else 1,
      by
        funext i
        by_cases h : p i
        · simp only [Pi.mul_apply, h, ite_true, Pi.one_apply]
          exact congrFun g.val.val_inv i
        · simp only [Pi.mul_apply, h, ite_false, mul_one, Pi.one_apply],
      by
        funext i
        by_cases h : p i
        · simp only [Pi.mul_apply, h, ite_true, Pi.one_apply]
          exact congrFun g.val.inv_val i
        · simp only [Pi.mul_apply, h, ite_false, mul_one, Pi.one_apply]⟩,
    by
      rw [AlgebraInvolution.mem_unitary_iff]
      funext i
      have hg := congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp g.property) i
      change g.val.val i *
        signatureAdjoint n (if i = d then n - 1 else n) (g.val.val i) = 1 at hg
      change (if p i then g.val.val i else 1) *
        signatureAdjoint n (if i = d then n - 1 else n) (if p i then g.val.val i else 1) = 1
      by_cases h : p i
      · simp only [h, ite_true]
        exact hg
      · simp only [h, ite_false, one_mul]
        exact (signatureAdjoint n _).apply_one⟩
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    funext i
    change (if p i then (1 : Matrix (Fin n) (Fin n) ℂ) else 1) = 1
    split_ifs <;> rfl
  map_mul' g h := by
    apply Subtype.ext
    apply Units.ext
    funext i
    change (if p i then g.val.val i * h.val.val i else 1) =
      (if p i then g.val.val i else 1) * (if p i then h.val.val i else 1)
    split_ifs <;> simp

theorem harrisUnitaryRestrict_apply (p : I → Prop) [DecidablePred p] (g : G) (i : I) :
    (harrisUnitaryRestrict p g).val.val i = if p i then g.val.val i else 1 :=
  rfl

/-- Every element is the product of its part at the distinguished place and its part at the
other places. -/
theorem harrisUnitaryRestrict_mul_restrict (g : G) :
    harrisUnitaryRestrict (· = d) g * harrisUnitaryRestrict (· ≠ d) g = g := by
  apply Subtype.ext
  apply Units.ext
  funext i
  change (harrisUnitaryRestrict (· = d) g).val.val i *
    (harrisUnitaryRestrict (· ≠ d) g).val.val i = g.val.val i
  rw [harrisUnitaryRestrict_apply, harrisUnitaryRestrict_apply]
  by_cases h : i = d <;> simp [h]

end Restrict

/-! ## The ball discrete series -/

section Ball

variable {m : ℕ} (wt : Fin (m + 2) → ℤ) (hwt : Antitone wt)
variable {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (m + 2) I d
local notation "K" => harrisUnitaryCompact (m + 2) I d
local notation "L" => HarrisUnitaryLieAlgebra (m + 2) I
local notation "eB" => harrisBallWeightExponents wt
local notation "sB" => harrisBallPositiveWeight wt 0
local notation "kB" => harrisBallNegativeWeight wt
local notation "π" => harrisBallDiscreteSeries wt hwt (d := d)

/-- The differential of the ball discrete series on its compact-finite vectors. -/
def harrisBallDiscreteSeriesLie :
    L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite ((π).comp (K).subtype)).toSubmodule :=
  ballUnitaryCompactFiniteLieAction (ballLeviDualSectionWeight eB sB kB (harrisBallWeightBound wt hwt))
    (ballLeviDualAction eB sB kB) (isRegular_ballLeviDualAction eB sB kB)
    (ballLeviDualSectionWeight_apply eB sB kB (harrisBallWeightBound wt hwt)) (d := d)
    (isIrreducibleOnStabilizer_ballLeviDualAction eB sB kB)

/-- The ball discrete series differentiates along every tangent curve. -/
theorem hasDerivAt_harrisBallDiscreteSeries {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (v : (continuousFinite ((π).comp (K).subtype)).toSubmodule) :
    HasDerivAt (fun t => π (γ t) (v : HarrisBallDiscreteSeriesSpace wt hwt))
      (harrisBallDiscreteSeriesLie wt hwt Y v : HarrisBallDiscreteSeriesSpace wt hwt) 0 :=
  hasDerivAt_ballUnitaryPolynomialAction _ _ _ _ _ hγ v

theorem isHarrisUnitaryExponentialDifferential_harrisBallDiscreteSeries :
    IsHarrisUnitaryExponentialDifferential π (harrisBallDiscreteSeriesLie wt hwt) :=
  fun X hX v => hasDerivAt_harrisBallDiscreteSeries wt hwt (isHarrisUnitaryTangent_expCurve X hX) v

omit [Fintype I] in
/-- The ball discrete series is trivial on elements whose coordinate at the distinguished
place is the identity. -/
theorem harrisBallDiscreteSeries_eq_one {g : G} (hg : g.val.val d = 1) : π g = 1 := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [harrisBallDiscreteSeries_scalar wt hwt g 1
    (by change g.val.val d = ((1 : ℂˣ) : ℂ) • 1; rw [hg, Units.val_one, one_smul]) v,
    _root_.one_zpow, Units.val_one, one_smul, one_apply_eq_self]

end Ball

/-! ## The tensor product -/

section Tensor

variable {m : ℕ} (wt : Fin (m + 2) → ℤ) (hwt : Antitone wt)
variable {I : Type} [Fintype I] [DecidableEq I] {d : I}
variable (e : {i : I // i ≠ d} → Fin (m + 2) → ℕ) (c : {i : I // i ≠ d} → ℤ)

local notation "G" => HarrisUnitaryGroup (m + 2) I d
local notation "K" => harrisUnitaryCompact (m + 2) I d
local notation "L" => HarrisUnitaryLieAlgebra (m + 2) I
local notation "I₀" => {i : I // i ≠ d}
local notation "π" => harrisBallDiscreteSeries wt hwt (d := d)
local notation "σ" => harrisCompactPlaceAction e c

/-- A placewise scalar acts in the compact-place factor by the product over the compact
places of the scalar powers `hwTwistPlaceDegree e c i`. -/
theorem harrisCompactPlaceAction_scalar (g : G) (t : I → ℂˣ)
    (ht : ∀ i, g.val.val i = (t i : ℂ) • 1) :
    σ g = ((∏ i : I₀, t i.val ^ hwTwistPlaceDegree e c i : ℂˣ) : ℂ) • 1 := by
  have hu : harrisCompactPlaceUnits g =
      fun i : I₀ => GeneralLinearGroup.scalar (Fin (m + 2)) (t i.val) := by
    funext i
    apply Units.ext
    change g.val.val i.val = _
    rw [ht, GeneralLinearGroup.coe_scalar, scalar_apply, smul_one_eq_diagonal]
  rw [harrisCompactPlaceAction_apply, hu, hwTwist_piScalar, GeneralLinearGroup.coe_scalar,
    scalar_apply, ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Units.mul_inv]

/-- The Hilbert space of the tensor product: `hwDim e`-tuples of vectors of the ball
discrete series. -/
abbrev HarrisCompactTensorSpace : Type :=
  PiLp 2 (fun _ : Fin (hwDim e) => HarrisBallDiscreteSeriesSpace wt hwt)

local notation "H" => HarrisCompactTensorSpace wt hwt e

/-- The ball discrete series at the distinguished place tensored with the compact-place
factor `harrisCompactPlaceAction e c`. -/
def harrisCompactTensorDiscreteSeries : G →* (H →L[ℂ] H) :=
  matrixTensorAction σ π

local notation "T" => harrisCompactTensorDiscreteSeries wt hwt (d := d) e c

/-- The differential of the tensor product on its compact-finite vectors. -/
def harrisCompactTensorLie :
    L →ₗ⁅ℂ⁆ Module.End ℂ (continuousFinite ((T).comp (K).subtype)).toSubmodule :=
  matrixTensorFiniteLie σ π K (harrisCompactPlaceLie e c) (harrisBallDiscreteSeriesLie wt hwt)

theorem isContinuousRepresentation_harrisCompactTensorDiscreteSeries :
    IsContinuousRepresentation T :=
  continuous_matrixTensorAction σ π (continuous_harrisCompactPlaceAction e c)
    (continuous_harrisBallDiscreteSeries wt hwt)

theorem inner_harrisCompactTensorDiscreteSeries (g : G) (x y : H) :
    ⟪T g x, T g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_matrixTensorAction σ π (harrisCompactPlaceAction_mem_unitaryGroup e c)
    (inner_harrisBallDiscreteSeries wt hwt) g x y

theorem norm_harrisCompactTensorDiscreteSeries (g : G) (x : H) : ‖T g x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) x,
    inner_harrisCompactTensorDiscreteSeries wt hwt e c g x x]

theorem isTopologicallyIrreducible_harrisCompactTensorDiscreteSeries :
    IsTopologicallyIrreducible T := by
  have : Nonempty (Fin (hwDim e)) := Fin.pos_iff_nonempty.mp (hwDim_pos e)
  refine isTopologicallyIrreducible_matrixTensorAction σ π
    (span_range_harrisCompactPlaceAction e c) (fun g => ?_) (fun g => ?_)
    (isTopologicallyIrreducible_harrisBallDiscreteSeries wt hwt)
  · refine ⟨harrisUnitaryRestrict (· ≠ d) g, ?_, ?_⟩
    · apply harrisBallDiscreteSeries_eq_one
      simp [harrisUnitaryRestrict_apply]
    · apply harrisCompactPlaceAction_eq_of_coord
      intro i
      simp [harrisUnitaryRestrict_apply, i.property]
  · refine ⟨harrisUnitaryRestrict (· = d) g, ?_, ?_⟩
    · apply harrisCompactPlaceAction_eq_one
      intro i
      simp [harrisUnitaryRestrict_apply, i.property]
    · have h1 : π (harrisUnitaryRestrict (· ≠ d) g) = 1 := by
        apply harrisBallDiscreteSeries_eq_one
        simp [harrisUnitaryRestrict_apply]
      conv_rhs => rw [← harrisUnitaryRestrict_mul_restrict g]
      rw [map_mul, h1, mul_one]

theorem isAdmissible_harrisCompactTensorDiscreteSeries : Langlands.Archimedean.IsAdmissible T K :=
  isAdmissible_matrixTensorAction σ π K (continuous_harrisCompactPlaceAction e c)
    (harrisCompactPlaceAction_mem_unitaryGroup e c) (isAdmissible_harrisBallDiscreteSeries wt hwt)

theorem isHarrisUnitaryExponentialDifferential_harrisCompactTensorDiscreteSeries :
    IsHarrisUnitaryExponentialDifferential T (harrisCompactTensorLie wt hwt e c) :=
  isHarrisUnitaryExponentialDifferential_matrixTensorAction e c π (harrisBallDiscreteSeriesLie wt hwt)
    (isHarrisUnitaryExponentialDifferential_harrisBallDiscreteSeries wt hwt)

/-- The tensor product differentiates along every tangent curve. -/
theorem hasDerivAt_harrisCompactTensorDiscreteSeries {γ : ℝ → G} {Y : L}
    (hγ : IsHarrisUnitaryTangent γ Y) (v : (continuousFinite ((T).comp (K).subtype)).toSubmodule) :
    HasDerivAt (fun t => T (γ t) (v : H)) (harrisCompactTensorLie wt hwt e c Y v : H) 0 :=
  hasDerivAt_harrisCompactPlace_matrixTensorFiniteLie e c π (harrisBallDiscreteSeriesLie wt hwt) hγ
    (fun v => hasDerivAt_harrisBallDiscreteSeries wt hwt hγ v) v

theorem isGKModule_harrisCompactTensorDiscreteSeries :
    (harrisUnitaryStabilizerPair (m + 2) I d).IsGKModule
      (continuousFinite ((T).comp (K).subtype)).toRepresentation (harrisCompactTensorLie wt hwt e c) :=
  harrisUnitary_isGKModule_of_exp T (harrisCompactTensorLie wt hwt e c)
    (isHarrisUnitaryExponentialDifferential_harrisCompactTensorDiscreteSeries wt hwt e c)
    (by omega) (isContinuousRepresentation_harrisCompactTensorDiscreteSeries wt hwt e c)
    (norm_harrisCompactTensorDiscreteSeries wt hwt e c)

/-- A placewise scalar `t` acts by `∏_{i ≠ d} t i ^ hwTwistPlaceDegree e c i · t d ^ ∑ wt`. -/
theorem harrisCompactTensorDiscreteSeries_scalar (g : G) (t : I → ℂˣ)
    (ht : ∀ i, g.val.val i = (t i : ℂ) • 1) (x : H) :
    T g x = (((∏ i : I₀, t i.val ^ hwTwistPlaceDegree e c i) * t d ^ (∑ j, wt j) : ℂˣ) : ℂ) • x := by
  rw [Units.val_mul]
  exact matrixTensorAction_scalar σ π g _ _ (harrisCompactPlaceAction_scalar e c g t ht)
    (harrisBallDiscreteSeries_scalar wt hwt g (t d) (ht d)) x

variable [MeasurableSpace (HarrisUnitaryGroup (m + 2) I d)] [BorelSpace (HarrisUnitaryGroup (m + 2) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (m + 2) I d)] [MeasurableInv (HarrisUnitaryGroup (m + 2) I d)]

/-- All coefficients of the tensor product are square-integrable. -/
theorem memLp_harrisCompactTensorDiscreteSeries_coeff (μ : Measure G)
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (x y : H) : MemLp (fun g : G => ⟪x, T g y⟫_ℂ) 2 μ :=
  memLp_matrixTensorAction_coeff σ π μ (continuous_harrisCompactPlaceAction e c)
    (harrisCompactPlaceAction_mem_unitaryGroup e c)
    (memLp_harrisBallDiscreteSeries_coeff wt hwt μ) x y

end Tensor

end Langlands.Shimura
