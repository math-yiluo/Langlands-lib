import Langlands.Global.HermitianFrameMeasure

/-! # Expansion of the difference of Hermitian frame measures -/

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
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)

/-- Real measure of the unit patch, with finite test the lattice box and
level multiplicities given by the nonnegative part of `m`. -/
def frameMeasureSum : Measure X :=
  Measure.sum fun i => (ENNReal.ofReal (m i) * ν i (frameBox L)) • frameMeasure σ a dx dw dy i

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

private theorem integral_weighted_frameMeasure (i : rationalLevels σ) (r : ℝ≥0∞)
    {φ : X → ℂ} (h : Integrable φ (r • frameMeasure σ a dx dw dy i)) :
    ∫ p, φ p ∂r • frameMeasure σ a dx dw dy i =
      (r.toReal : ℂ) * frameIntegral σ a dx dw dy i φ := by
  rw [integral_smul_measure, Complex.real_smul]
  rcases eq_or_ne r 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne r ⊤ with ht | ht
  · simp [ht]
  rw [integral_frameMeasure σ a dx dw dy i ((integrable_smul_measure h0 ht).mp h)]

/-- A measure with the given restriction has an absolutely convergent
expansion when tested against an integrable function vanishing off the patch. -/
theorem hasSum_frameMeasure (hm : ∀ i, 0 ≤ m i) (μ : Measure X)
    (he : μ.restrict {p : X | IsUnit p.2.1} = frameMeasureSum σ a dx dw dy L ν m)
    {φ : X → ℂ} (hφ : Integrable φ μ) (hu : ∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) :
    HasSum (fun i => ((m i * (ν i).real (frameBox L) : ℝ) : ℂ) *
      frameIntegral σ a dx dw dy i φ) (∫ p, φ p ∂μ) := by
  have hi : Integrable φ (frameMeasureSum σ a dx dw dy L ν m) := he ▸ hφ.restrict
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {p : X | IsUnit p.2.1}) hu, he]
  unfold frameMeasureSum at hi ⊢
  convert! hasSum_integral_measure hi using 1
  funext i
  rw [integral_weighted_frameMeasure σ a dx dw dy i _ (hi.mono_measure (Measure.le_sum
    (fun j => (ENNReal.ofReal (m j) * ν j (frameBox L)) • frameMeasure σ a dx dw dy j) i)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hm i), measureReal_def]

/-- The discrepancy between two ambient measures on real triples. -/
def frameDiscrepancy (μ ρ : Measure X) (φ : X → ℂ) : ℂ :=
  (∫ p, φ p ∂μ) - ∫ p, φ p ∂ρ

theorem hasSum_frameDiscrepancy (hm : ∀ i, 0 ≤ m i) (hc : 0 ≤ c) (μ ρ : Measure X)
    (hμ : μ.restrict {p : X | IsUnit p.2.1} = frameMeasureSum σ a dx dw dy L ν m)
    (hρ : ρ.restrict {p : X | IsUnit p.2.1} = frameMeasureSum σ a dx dw dy L ν (fun _ => c))
    {φ : X → ℂ} (hφ : Integrable φ μ) (hφ' : Integrable φ ρ)
    (hu : ∀ p : X, ¬ IsUnit p.2.1 → φ p = 0) :
    HasSum (fun i => frameWeight σ L ν m c i * frameIntegral σ a dx dw dy i φ)
      (frameDiscrepancy μ ρ φ) := by
  have h := (hasSum_frameMeasure σ a dx dw dy L ν m hm μ hμ hφ hu).sub
    (hasSum_frameMeasure σ a dx dw dy L ν (fun _ => c) (fun _ => hc) ρ hρ hφ' hu)
  simpa only [frameDiscrepancy, frameWeight, sub_mul, Complex.ofReal_sub] using h

/-- Equality of the two indicated masses from a uniform discrepancy bound
and two positive measure identities on the real unit patch. -/
theorem masses_eq_of_frameMeasures [IsSimpleRing B] [Submodule.IsLattice ℚ L]
    (hσ : σ.IsSecondKind) (h1 : (1 : B) ∈ L)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (hc : 0 ≤ c) (μ ρ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ρ]
    (hμ : μ.restrict {p : X | IsUnit p.2.1} = frameMeasureSum σ a dx dw dy L ν m)
    (hρ : ρ.restrict {p : X | IsUnit p.2.1} = frameMeasureSum σ a dx dw dy L ν (fun _ => c))
    (hbound : ∀ φ : SchwartzMap X ℂ, ∃ M : ℝ, ∀ t : ℝˣ, 0 < (t : ℝ) →
      ∀ u, ‖frameDiscrepancy μ ρ (frameAction σ a t u φ)‖ ≤ M) : m a = c ∧ m 0 = c := by
  refine masses_eq_of_bounded_discrepancy σ a dx dw dy L ν m c hσ h1 hν ha hz hfa hfz
    (frameDiscrepancy μ ρ) ?_ hbound
  intro φ hφ hk hu
  exact (hasSum_frameDiscrepancy σ a dx dw dy L ν m c hm hc μ ρ hμ hρ
    (hφ.integrable_of_hasCompactSupport hk) (hφ.integrable_of_hasCompactSupport hk) hu).tsum_eq.symm

end Langlands.Global.WeilSiegel
