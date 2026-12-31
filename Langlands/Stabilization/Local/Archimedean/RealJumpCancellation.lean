import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Cancellation of the two modified jumps at a real wall (IX.8.2) -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- Coordinates for one real root at a simple wall. The chart on the compact
side of the Cayley transform is centred at the wall point. -/
structure RealWall (n : ℕ) where
  point : EuclideanSpace ℝ (Fin n)
  Hd : EuclideanSpace ℝ (Fin n)
  root : Module.Dual ℝ (EuclideanSpace ℝ (Fin n))
  wall : root point = 0
  transverse : root Hd ≠ 0
  length : ℝ
  pos : 0 < length
  splitClass : Bool
  reflection : Module.End ℂ (MvPolynomial (Fin n) ℂ)
  involution : Function.Involutive reflection
  Hc : EuclideanSpace ℝ (Fin n)
  cayley : MvPolynomial (Fin n) ℂ ≃ₗ[ℂ] MvPolynomial (Fin n) ℂ

namespace RealWall
variable {n : ℕ} (W : RealWall n)
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

def line (r : ℝ) := W.point + r • W.Hd

def modified (I L : E → ℂ) (X : E) :=
  I X + ((W.length * Real.log |W.root X| : ℝ) : ℂ) * L X

def coefficient : ℂ :=
  (2 : ℂ) ^ (1 + W.splitClass.toNat) * Real.pi * Complex.I * W.length

/-- The parts of IX.4.1 and IX.4.3 used for the defect. `L` and `K` are the
larger Levi orbital functions in the split and compact Cartans. -/
def Jump (I L K : E → ℂ) : Prop :=
  ∀ U : P, ∃ a b c : ℂ,
    Tendsto (fun r => constantCoefficientOperator U (W.modified I L) (W.line r))
      (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
    Tendsto (fun r => constantCoefficientOperator U (W.modified I L) (W.line r))
      (𝓝[<] (0 : ℝ)) (𝓝 b) ∧
    Tendsto (fun r : ℝ => constantCoefficientOperator (W.cayley U) K (r • W.Hc))
      (𝓝[>] (0 : ℝ)) (𝓝 c) ∧
    (W.reflection U = U → a = b) ∧
    (W.reflection U = -U → a - b = W.coefficient * c)

/-- Matching one-sided limits on the split line for every derivative. -/
def Matches (g : E → ℂ) : Prop :=
  ∀ U : P, ∃ a : ℂ,
    Tendsto (fun r => constantCoefficientOperator U g (W.line r)) (𝓝[>] (0 : ℝ)) (𝓝 a) ∧
    Tendsto (fun r => constantCoefficientOperator U g (W.line r)) (𝓝[<] (0 : ℝ)) (𝓝 a)

end RealWall

/-- The real wall calculation of IX.8.2 (9). The smoothness and equality
hypotheses are local on the two punctured charts. -/
def RealJumpCancellationStatement : Prop :=
  ∀ {n : ℕ} (W : RealWall n) (s t : Set (EuclideanSpace ℝ (Fin n))),
    IsOpen s → IsOpen t → (∀ᶠ r in 𝓝[≠] (0 : ℝ), W.line r ∈ s) →
    (∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r • W.Hc ∈ t) →
    ∀ I J L L' K K' : EuclideanSpace ℝ (Fin n) → ℂ,
    W.Jump I L K → W.Jump J L' K' →
    ContDiffOn ℝ ∞ (W.modified I L) s → ContDiffOn ℝ ∞ (W.modified J L') s →
    Set.EqOn L' L s → Set.EqOn K' K t → W.Matches (J - I)

end Langlands.Stabilization.Local.Archimedean
