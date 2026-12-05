import Langlands.Shimura.Unitary.KottwitzChartStableMatching
import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingStatement

/-! # The family of split unramified charts -/

open NumberField

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]

/-- The family consisting of every unramified chart at each prime at which all places
of `E` split in `K`. -/
def ChartFamily.splitAbovePrime (σ : SecondKindInvolution E K A) (n : ℕ) :
    ChartFamily σ n :=
  fun p _ _ => IsSplitAbovePrime E K p

/-- The split-chart identity gives stable orbital matching on the split chart family. -/
theorem stableOrbitalMatchingOn_splitAbovePrime_of_splitChart
    (h : SplitChartStableOrbitalMatchingStatement.{u, v, w, uU})
    {σ : SecondKindInvolution E K A} {n : ℕ}
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ) (nfun : (K →+* ℂ) → ℕ) :
    StableOrbitalMatchingOn.{u, v, w, uU} hΦ nfun (ChartFamily.splitAbovePrime σ n) := by
  intro p _ c hsplit θ j _ D B
  exact h E K A σ n p hsplit c θ Φ hΦ nfun j D B

end Langlands.Shimura.KottwitzLocal
