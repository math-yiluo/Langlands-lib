import Langlands.Stabilization.Local.Weighted.CorrectionLimit
import Langlands.Stabilization.Local.Weighted.RhoProjectionStatement

/-! # Removing the common singularity in real correction factors -/

noncomputable section

open Classical Filter Langlands.GMFamily Langlands.Stabilization.Local.Weighted
open scoped RealInnerProductSpace ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The real quotient for the multiple `nα`, written without division. -/
def multipleScale (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, Real.exp x ^ i * Real.exp (-x) ^ (n - 1 - i)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The root base at `exp H` in the logarithmic chart of the split torus. -/
def expRootBase (H α : E) : ℝ := |Real.exp ⟪α, H⟫ - Real.exp (-⟪α, H⟫)|

/-- Regular logarithms of perturbations for the nonzero roots in `T`. -/
def regularHeights (T : Finset E) : Set E := {H | ∀ α ∈ T, ⟪α, H⟫ ≠ 0}

/-- The base left after dividing by the indivisible root base. The default
outside positive multiples is one. On a root system the pair is unique. -/
def residualBase (I : Finset E) (H δ : E) : ℝ :=
  if h : ∃ p : E × ℕ, p.1 ∈ I ∧ 0 < p.2 ∧ δ = p.2 • p.1 then
    multipleScale h.choose.2 ⟪h.choose.1, H⟫
  else 1

/-- MW II.1.5 in real logarithmic coordinates. After the sums of the
coefficient differences vanish on every set of positive multiples, the
comparison family has a smooth extension in the height and spectral variables.
The last limit is for fixed spectral parameter. -/
def RootComparisonStatement
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (I : Finset a) (d : a → a) : Prop :=
  let T := (restrictedRoots a R).erase 0
  IndivisibleSystem T I → (∀ α ∈ I, ∑ δ ∈ positiveMultiples T α, d δ = 0) →
  let c := fun H => correctionFamily a d (expRootBase H)
  let r := fun H => correctionFamily a d (residualBase I H)
  let l := 𝓝[regularHeights T] (0 : a)
  l.NeBot ∧
  (∀ α ∈ I, ∀ n : ℕ, 0 < n → n • α ∈ T →
    residualBase I 0 (n • α) = n ∧
    ∀ H : a, expRootBase H (n • α) = residualBase I H (n • α) * expRootBase H α) ∧
  (∀ S ∈ parabolics R a,
    ContDiff ℝ ∞ (fun z : a × StrongDual ℝ a => r z.1 S z.2) ∧
    (∀ H ∈ regularHeights T, c H S = r H S) ∧
    ∀ Λ : StrongDual ℝ a, Tendsto (fun H => c H S Λ) l (𝓝 (r 0 S Λ))) ∧
  ∀ (Q : Finset E) (Λ : StrongDual ℝ a),
    Tendsto (fun H => dPrime R a (c H) Q Λ) l (𝓝 (dPrime R a (r 0) Q Λ))

end Langlands.Stabilization.Local.WeightedReal
