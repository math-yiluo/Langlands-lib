import Langlands.Global.HermitianFrameComparison
import Langlands.Global.HermitianSmoothTest

/-! # The real action on the Hermitian fiber expansion -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)

theorem realLineValue_smooth : ContDiff ℝ ∞ (realLineValue σ a) := by
  have h : ContDiff ℝ ∞ (σ.baseChange ℝ) :=
    (σ.baseChange ℝ).linear.toContinuousLinearMap.contDiff
  exact (h.mul contDiff_const).mul contDiff_id

/-- The Hermitian value on all real triples. -/
def realFrameValue (p : X) : A :=
  (σ.baseChange ℝ).hyperbolicValue (realLineValue σ a) p.1 p.2.1 p.2.2

theorem realFrameValue_smooth : ContDiff ℝ ∞ (realFrameValue σ a) := by
  have h : ContDiff ℝ ∞ (σ.baseChange ℝ) :=
    (σ.baseChange ℝ).linear.toContinuousLinearMap.contDiff
  have hq := realLineValue_smooth σ a
  unfold realFrameValue AlgebraInvolution.hyperbolicValue
  fun_prop

/-- Normalized real dilation followed by multiplication by a character of the value. -/
def frameAction (t : ℝˣ) (u : Dual ℝ A) (φ : X → ℂ) (p : X) : ℂ :=
  ((t : ℝ) ^ (3 * finrank ℝ σ.realSkew) • φ ((t : ℝ) • p)) *
    (realModulation (realFrameValue σ a p) u : ℂ)

theorem frameAction_continuous (t : ℝˣ) (u : Dual ℝ A) {φ : X → ℂ} (h : Continuous φ) :
    Continuous (frameAction σ a t u φ) := by
  have hφ : Continuous (fun p : X => φ ((t : ℝ) • p)) := h.comp (continuous_id.const_smul (t : ℝ))
  refine (hφ.const_smul ((t : ℝ) ^ (3 * finrank ℝ σ.realSkew))).mul ?_
  exact continuous_subtype_val.comp (Real.continuous_probChar.comp
    (u.continuous_of_finiteDimensional.comp (realFrameValue_smooth σ a).continuous))

theorem frameAction_compact (t : ℝˣ) (u : Dual ℝ A) {φ : X → ℂ} (h : HasCompactSupport φ) :
    HasCompactSupport (frameAction σ a t u φ) := by
  refine IsCompact.of_isClosed_subset (h.comp_smul t.ne_zero) isClosed_closure (closure_mono ?_)
  intro x hx hzero
  exact hx (by simp [frameAction, show φ ((t : ℝ) • x) = 0 from hzero])

variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)

/-- Evaluate a test on the real unit chart of a rational level. -/
def frameIntegral (i : rationalLevels σ) (φ : X → ℂ) : ℂ :=
  (σ.baseChange ℝ).hyperbolicChartIntegral (realLineValue σ a) σ.realSkew.subtype dx dw dy
    (realLevel σ i) (fun x y z => φ (x, y, z))

/-- On a rational fiber the character in the real action factors out of all three integrals. -/
theorem frameIntegral_action (i : rationalLevels σ) (t : ℝˣ) (u : Dual ℝ A) (φ : X → ℂ) :
    frameIntegral σ a dx dw dy i (frameAction σ a t u φ) =
      frameIntegral σ a dx dw dy i (fun p => (t : ℝ) ^ (3 * finrank ℝ σ.realSkew) •
        φ ((t : ℝ) • p)) * (realModulation (realLevel σ i) u : ℂ) := by
  have he (x : A) (w : σ.realSkew) (y : Aˣ) : realFrameValue σ a
      (x, y, (σ.baseChange ℝ).hyperbolicLast (realLineValue σ a) (realLevel σ i) x y w) =
      realLevel σ i :=
    ((σ.baseChange ℝ).hyperbolicValue_skew_last (realLineValue σ a) (realLevel σ i)
      (realLevel_symmetric σ i) x (realLineValue_symmetric σ a x) y w w.property).1
  simp only [frameIntegral, AlgebraInvolution.hyperbolicChartIntegral, frameAction,
    Submodule.subtype_apply, he, integral_mul_const]

private theorem action_singular (T : ChartTest A) (t : ℝˣ) (u : Dual ℝ A)
    (p : X) (hp : ¬ IsUnit p.2.1) :
    frameAction σ a t u (T.onTriples (σ.baseChange ℝ) (realLineValue σ a)) p = 0 := by
  have hy : ¬ IsUnit ((t : ℝ) • p.2.1) := by
    rintro ⟨y, hy⟩
    apply hp
    refine ⟨t⁻¹ • y, ?_⟩
    rw [Units.val_smul, hy]
    exact inv_smul_smul t p.2.1
  unfold frameAction
  rw [show (t : ℝ) • p = ((t : ℝ) • p.1, (t : ℝ) • p.2.1, (t : ℝ) • p.2.2) from rfl,
    T.onTriples_singular _ _ _ _ _ hy, smul_zero, zero_mul]

variable (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)

/-- Expansion of a modulated dilation of the separated test as a sum of chart integrals. -/
theorem frameSum_eq_action_series (T : ChartTest A) (t : ℝˣ) (u : Dual ℝ A) :
    frameSum σ a L ν m c dx dw dy T.separated T.level t u =
      ∑' i, frameWeight σ L ν m c i * frameIntegral σ a dx dw dy i
        (frameAction σ a t u (T.onTriples (σ.baseChange ℝ) (realLineValue σ a))) := by
  unfold frameSum chartLevelSum fiberSeries
  apply tsum_congr
  intro i
  rw [frameIntegral_action, ← mul_assoc]
  rfl

/-- A discrepancy functional with a fiber expansion on the real unit chart
and bounded on the modulated dilations of each Schwartz test compares the
two masses. No expansion is needed for tests nonzero on singular middle coordinates. -/
theorem masses_eq_of_bounded_discrepancy [IsSimpleRing B] [Submodule.IsLattice ℚ L]
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hσ : σ.IsSecondKind) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (D : (X → ℂ) → ℂ)
    (hD : ∀ φ : X → ℂ, Continuous φ → HasCompactSupport φ →
      (∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) →
      D φ = ∑' i, frameWeight σ L ν m c i * frameIntegral σ a dx dw dy i φ)
    (hbound : ∀ φ : SchwartzMap X ℂ, ∃ M : ℝ, ∀ t : ℝˣ, 0 < (t : ℝ) →
      ∀ u, ‖D (frameAction σ a t u φ)‖ ≤ M) : m a = c ∧ m 0 = c := by
  obtain ⟨T, hf⟩ := ChartTest.exists_normalized σ.realSkew dx dw dy
  have hq := realLineValue_smooth σ a
  obtain ⟨M, hM⟩ := hbound (T.schwartz (σ.baseChange ℝ) (realLineValue σ a) hq)
  refine masses_eq_of_frameSum σ a L ν m c dx dw dy T.separated T.level hσ h1 hν ha hz hfa hfz
    hf T.level_compact T.level_smooth.continuous.continuousAt (by rw [T.level_zero]; exact one_ne_zero)
    (M := M) ?_
  intro t ht u
  rw [frameSum_eq_action_series, ← hD _ (frameAction_continuous σ a t u
    (T.smooth_onTriples _ _ hq).continuous) (frameAction_compact σ a t u
    (T.compact_onTriples _ _ hq.continuous)) (action_singular σ a T t u)]
  exact hM t ht u

end Langlands.Global.WeilSiegel
