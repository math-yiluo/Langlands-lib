import Langlands.Endoscopy.CoTempered.InitialZeta
import Langlands.Endoscopy.CoTempered.JacquetBlocks

/-! # The two outer intervals in the gamma comparison of AGIKMS §7.4 -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open _root_.Langlands.Endoscopy.LocalFactor

universe u

/-- Reciprocal zeta factor with doubled weights `a` and `b`, for `z = q^(-μ)`. -/
def jacquetEuler (q : ℝ) (z : ℂ) (a b : ℤ) (s : ℂ) : ℂ :=
  let R := (Real.sqrt q : ℂ)
  1 - z * Complex.exp (-s * Real.log q) * (R ^ (-b) / R ^ a)

/-- Successive zeta ratios over `k` consecutive weights starting at `b / 2`. -/
def jacquetInterval (q : ℝ) (z : ℂ) (a b : ℤ) (k : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range k,
    jacquetEuler q z a (b + 2 * (j : ℤ)) s / jacquetEuler q z a (b + 2 * (j : ℤ) + 2) s

/-- Single spectral class and GL weight, before reflecting the positive interval. -/
def jacquetTerm (q : ℝ) (z : ℂ) (a : ℤ) (d t : ℕ) (s : ℂ) : ℂ :=
  let R := (Real.sqrt q : ℂ)
  let T := Complex.exp (-s * Real.log q)
  let k := (t - d) / 2
  (-R ^ a / (R * z * T)) ^ (t - d) *
    jacquetInterval q z a (1 - (t : ℤ)) k s * jacquetInterval q z a ((d : ℤ) - 1) k s

/-- Product over the GL weights and the spectral multiset, with both intervals. -/
def jacquetProduct (q : ℝ) (X : Multiset ℂ) (n d t : ℕ) (s : ℂ) : ℂ :=
  ∏ i ∈ Finset.range n, (X.map fun z => jacquetTerm q z (2 * (i : ℤ) + 1 - (n : ℤ)) d t s).prod

/-- Analytic step of §7.4 conditional on the §7.3 zeta evaluation. The first conclusion
is equality of punctured germs, the second gives the common extended value. -/
def JacquetZetaStatement : Prop :=
  InitialZetaStatement → ∀ {W : Type u} [DecidableEq W] (q : ℝ) (X : Multiset ℂ)
    (b ρ : W) (n d t : ℕ), 1 < q → (∀ z ∈ X, ‖z‖ = 1) → X.map (·⁻¹) = X →
    X.count 1 = (if b = ρ then 1 else 0) → 0 < n → 2 ≤ d → d ≤ t → d % 2 = t % 2 →
    let f := fun s => zetaBlock q X n t s / zetaBlock q X n d s
    jacquetProduct q X n d t =ᶠ[𝓝[≠] 0] f ∧ ExtendsAtZero f (jacquetSign b ρ n d t)

end Langlands.Endoscopy.CoTempered
