import Langlands.Stabilization.Local.WeightedReal.RealWallAlgebra

/-! # Smooth extension from samples on a regular chart -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The algebra of functions obtained by evaluating wall expressions on
parameter points with height `h` and spatial coordinate `x`. -/
def chartAlgebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Y : Type*} (T : Finset E) (h : Y → E) (x : Y → V) : Subalgebra ℝ (Y → ℝ) :=
  (wallAlgebra T V).map (AlgHom.pi fun y =>
    Pi.evalAlgHom ℝ (fun _ : E × V => ℝ) (h y, x y))

/-- Two-sided samples at each nearby regular height give a smooth family
agreeing with the prescribed chart values and polynomial in space with
uniform line degree near height zero. -/
def RealWallExtensionStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type*} (T : Finset E) (h : Y → E) (x : Y → V) (p : Y → F)
    (μ : Measure V) [μ.IsAddHaarMeasure] : Prop :=
  0 ∉ T → (∀ f : F →ₗ[ℝ] ℝ, (fun y => f (p y)) ∈ chartAlgebra T h x) →
  (∃ (K : Set V) (b B c : ℝ), IsCompact K ∧ 0 < b ∧ 0 < c ∧
    ∀ᶠ H in 𝓝[regularHeights T] (0 : E),
      c ≤ μ.real {v ∈ K | ∃ y, h y = H ∧ x y = v ∧ b ≤ ‖p y‖ ∧ ‖p y‖ ≤ B}) →
  ∃ (W : E × V → F) (d : ℕ), ContDiff ℝ ∞ W ∧
    (∀ᶠ H in 𝓝 (0 : E), PolynomialOnLines d (fun v => W (H, v)) ∧ ∃ v, W (H, v) ≠ 0) ∧
    ∀ᶠ H in 𝓝[regularHeights T] (0 : E), ∀ y, h y = H → W (H, x y) = p y

#check chartAlgebra
#check RealWallExtensionStatement

end Langlands.Stabilization.Local.WeightedReal
