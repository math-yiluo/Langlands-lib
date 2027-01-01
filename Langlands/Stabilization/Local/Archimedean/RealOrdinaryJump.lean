import Langlands.Stabilization.Local.Archimedean.RealJumpCancellation

/-! # The two boundary values at an ordinary real wall -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace Langlands.Stabilization.Local.Archimedean

/-- The right and left limits at zero, with no prescription at zero. -/
def WallLimits (f : ℝ → ℂ) (a b : ℂ) : Prop :=
  Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a) ∧ Tendsto f (𝓝[<] (0 : ℝ)) (𝓝 b)

/-- Split and compact traces for one differential symbol. -/
def JumpPair (f g : ℝ → ℂ) (k : ℂ) (even odd : Prop) : Prop :=
  ∃ a b c d, WallLimits f a b ∧ WallLimits g c d ∧ (even → a = b) ∧
    (odd → a - b = k * c ∧ a - b = -k * d)

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

namespace RealWall
variable (W : RealWall n)

def splitRay (U : P) (F : E → ℂ) (r : ℝ) : ℂ :=
  constantCoefficientOperator U F (W.line r)

def compactRay (U : P) (K : E → ℂ) (r : ℝ) : ℂ :=
  constantCoefficientOperator (W.cayley U) K (r • W.Hc)

/-- All four assertions of the jump relation for a modified split
function `F`, a larger Levi compact function `K` and coefficient `k`. -/
def JumpFormula (F K : E → ℂ) (k : ℂ) : Prop :=
  ∀ U, JumpPair (W.splitRay U F) (W.compactRay U K) k
    (W.reflection U = U) (W.reflection U = -U)

end RealWall

/-- The modified split and oriented compact derivatives in Arthur's
coordinates, with the Cayley transform included in `compact`. -/
structure ArthurWall (n : ℕ) where
  split : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (ℝ → ℂ)
  compact : MvPolynomial (Fin n) ℂ →ₗ[ℂ] (ℝ → ℂ)
  angle : ℝ

namespace ArthurWall
variable (D : ArthurWall n) (W : RealWall n)

/-- One-sided chamber regularity and Arthur's difference formula with
the compact symbol `C(wU) - C(U)`, before changing normalizations. -/
def Boundary : Prop :=
  ∀ U, (∃ a b, WallLimits (D.split U) a b) ∧
    (∃ c d, WallLimits (D.compact U) c d) ∧
    ∃ v : ℂ,
      Tendsto (fun r => D.split U r - D.split U (-r)) (𝓝[>] (0 : ℝ)) (𝓝 v) ∧
      Tendsto (fun r => (D.angle : ℂ) * (D.compact (W.reflection U) r - D.compact U r))
        (𝓝[≠] (0 : ℝ)) (𝓝 v)

/-- Comparison on the two punctured Cartans. The regular term in the
split chart accounts for the change of logarithm. The compact chart
uses opposite orientations on its two chambers. -/
def Normalization (I L K : E → ℂ) : Prop :=
  ∃ p q : ℂˣ,
    -(p : ℂ) * D.angle =
      (2 : ℂ) ^ W.splitClass.toNat * Real.pi * Complex.I * W.length * (q : ℂ) ∧
    ∀ U, ∃ R : ℝ → ℂ, ContinuousAt R 0 ∧
      (∀ᶠ r in 𝓝[≠] (0 : ℝ), W.splitRay U (W.modified I L) r = p * D.split U r + R r) ∧
      (∀ᶠ r in 𝓝[>] (0 : ℝ), W.compactRay U K r = q * D.compact U r) ∧
      (∀ᶠ r in 𝓝[<] (0 : ℝ), W.compactRay U K r = -(q : ℂ) * D.compact U r)

end ArthurWall

/-- IX.4.1 (i)–(iv) and the restriction used in IX.8.2. -/
def RealOrdinaryJumpStatement : Prop :=
  ∀ {n : ℕ} (W : RealWall n),
    (∀ F K k, W.JumpFormula F K k → ∀ U' : MvPolynomial (Fin n) ℂ,
      ∃ c d, WallLimits (fun r : ℝ => constantCoefficientOperator U' K (r • W.Hc)) c d) ∧
    (∀ I L K, W.JumpFormula (W.modified I L) K W.coefficient → W.Jump I L K) ∧
    ∀ (D : ArthurWall n) (I L K : EuclideanSpace ℝ (Fin n) → ℂ),
      D.Boundary W → D.Normalization W I L K →
      W.JumpFormula (W.modified I L) K W.coefficient

end Langlands.Stabilization.Local.Archimedean
