import Langlands.Stabilization.Local.Archimedean.GammaOne

/-! # The series for `Γ₁` in Mœglin–Waldspurger IX.5.4

On printed p. 1070 of volume 2, between (4) and (5), the series for `Γ₁` is taken in the
natural order of the positive integers. We state it for `gammaOneReg`, which also gives the
holomorphic value at `0`. The accompanying difference formula for the digamma function is
an absolutely summable identity obtained from Euler's limit for `Γ`. -/

noncomputable section

open Complex Filter Topology

namespace Langlands.Stabilization.Local.Archimedean

/-- The term of index `k` in the series of MW IX.5.4. The sum starts at `k = 1`. -/
def gammaOneTerm (s : ℂ) (k : ℕ) : ℂ := (-1 : ℂ) ^ k * k / (s ^ 2 - (k : ℂ) ^ 2)

/-- The difference formula for `ψ = Γ'/Γ` and the ordered partial sums of the series for `Γ₁`.
The latter converge at every complex point outside the nonzero integers. -/
def GammaOneSeriesStatement : Prop :=
  (∀ z w : ℂ, (∀ n : ℕ, z ≠ -n) → (∀ n : ℕ, w ≠ -n) →
    HasSum (fun n : ℕ => (w + n)⁻¹ - (z + n)⁻¹) (digamma z - digamma w)) ∧
  (∀ s : ℂ, (∀ k : ℤ, k ≠ 0 → s ≠ k) →
    Tendsto (fun N => ∑ j ∈ Finset.range N, gammaOneTerm s (j + 1)) atTop (𝓝 (gammaOneReg s)))

end Langlands.Stabilization.Local.Archimedean
