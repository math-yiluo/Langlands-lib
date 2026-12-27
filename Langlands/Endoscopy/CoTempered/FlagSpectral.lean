import Langlands.Endoscopy.CoTempered.ArthurMultipliers
import Langlands.Correspondence.ArithmeticPairEpsilonExistenceProof
import Langlands.Representation.RankinSelberg.NormalizedZetaEvaluation
import Langlands.Representation.RankinSelberg.SpectralRescaling

/-! # Rational functions for the two grades of the reflection -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor GenericIntertwining
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open CommonClosureWeilDeligne Langlands.Endoscopy.ClassicalReflection
open RankinSelberg

universe u
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

/-- An epsilon monomial times a quotient of Euler polynomials. Both
polynomials have constant term one. The equality concerns the literal
values before cancellation, also at zeros of the denominator. -/
structure SpectralFraction (q : ℕ) (f : ℂ → ℂ) where
  c : ℂˣ
  power : ℤ
  num : Polynomial ℂ
  den : Polynomial ℂ
  num_zero : num.eval 0 = 1
  den_zero : den.eval 0 = 1
  value : ∀ s, let t := spectralPoint q s
    f s = (c : ℂ) * t ^ power * num.eval t / den.eval t

namespace SpectralFraction
variable {q : ℕ} {f g : ℂ → ℂ} (A : SpectralFraction q f) (B : SpectralFraction q g)

/-- Two independent grades on the same spectral line. -/
def mul (hq : 1 < q) : SpectralFraction q (fun s => f s * g s) where
  c := A.c * B.c
  power := A.power + B.power
  num := A.num * B.num
  den := A.den * B.den
  num_zero := by rw [Polynomial.eval_mul, A.num_zero, B.num_zero, one_mul]
  den_zero := by rw [Polynomial.eval_mul, A.den_zero, B.den_zero, one_mul]
  value s := by
    dsimp only
    rw [A.value, B.value, Polynomial.eval_mul, Polynomial.eval_mul, Units.val_mul,
      zpow_add₀ (spectralPoint_ne_zero_of_pos (Nat.zero_lt_one.trans hq) s), div_mul_div_comm]
    congr 1
    ac_rfl

def scale (u : ℂˣ) : SpectralFraction q (fun s => (u : ℂ) * f s) where
  c := u * A.c
  power := A.power
  num := A.num
  den := A.den
  num_zero := A.num_zero
  den_zero := A.den_zero
  value s := by
    dsimp only
    rw [A.value, Units.val_mul, ← mul_div_assoc, ← mul_assoc, ← mul_assoc]

theorem right (hq : 1 < q) :
    ∃ a : ℝ, ∀ s : ℂ, a < s.re → A.num.eval (spectralPoint q s) ≠ 0 ∧
      A.den.eval (spectralPoint q s) ≠ 0 ∧ f s ≠ 0 := by
  obtain ⟨a,ha⟩ := exists_rightHalfPlane_eval_spectralPoint_ne_zero hq
    (A.num_zero.trans_ne one_ne_zero)
  obtain ⟨b,hb⟩ := exists_rightHalfPlane_eval_spectralPoint_ne_zero hq
    (A.den_zero.trans_ne one_ne_zero)
  refine ⟨max a b, fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hs
  refine ⟨ha s h₁, hb s h₂, ?_⟩
  rw [A.value]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (Units.ne_zero _)
    (zpow_ne_zero _ (spectralPoint_ne_zero_of_pos (Nat.zero_lt_one.trans hq) s)))
    (ha s h₁)) (hb s h₂)

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
  {ψ : AdditiveCharacter F (baseExtension F)} (μ : SelfDualMeasure F (baseExtension F) ψ)
  (U : GradedPair.{u,u} F (baseExtension F))

local notation "q₀" => F.canonicalTopologicalData.residueCardinality
local notation "Φ₀" => parameterFrobenius F (baseExtension F)
local notation "D₀" => pairDenominator F (baseExtension F) U.pair (Φ₀)
local notation "A₀" => WeilDeligne.kernelOperator U.pair (inertia F (baseExtension F)) (Φ₀).val
local notation "P₀" => eulerPolynomial (A₀)
local notation "E₀" => (Tower.epsilon μ U).val

private theorem euler_eval (s : ℂ) : (D₀) s = (P₀).eval (spectralPoint q₀ s) := by
  unfold pairDenominator spectralDenominator
  have he : residueCardinality F (baseExtension F) = (q₀ : ℝ) :=
    Correspondence.baseResidueCardinality_real F
  rw [spectralParameter_eq_cpow, he]
  simp [spectralPoint]

private theorem monomial : ∃ m : ℤ, ∀ s : ℂ,
    ((E₀) s : ℂ) = ((E₀) 0 : ℂ) * spectralPoint q₀ s ^ m := by
  let z := normalizedSystem.{u,u} F
  exact Correspondence.ArithmeticPairEpsilonExistence.conditionalEpsilonValue_monomial F
    z.val.1 z.val.2 z.property ψ μ.val U.pair U.cont (Φ₀)

private theorem weighted (s : ℂ) :
    spectralPoint q₀ ((U.weight : ℂ) * s) = spectralPoint q₀ s ^ U.weight := by
  induction U.weight with
  | zero => simp [spectralPoint]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, spectralPoint_add
      F.canonicalTopologicalData.residueCardinality_gt_one, ih, pow_succ, mul_comm]

/-- A full Weil–Deligne grade, with its monodromy correction and the
actual weight in both Euler polynomials and in the epsilon exponent. -/
def grade : SpectralFraction q₀ (Tower.modified μ U) where
  c := (E₀) 0
  power := (U.weight : ℤ) * (monomial μ U).choose
  num := (P₀).comp (Polynomial.X ^ U.weight)
  den := (P₀).comp (Polynomial.X ^ U.weight * Polynomial.C (spectralPoint q₀ 1))
  num_zero := by simp [zero_pow U.positive.ne']
  den_zero := by simp [zero_pow U.positive.ne']
  value s := by
    let t := (U.weight : ℂ) * s
    change ((E₀) t : ℂ) * ((D₀) (1 + t))⁻¹ / ((D₀) t)⁻¹ = _
    dsimp only
    rw [div_eq_mul_inv, inv_inv, mul_right_comm, ← div_eq_mul_inv,
      (monomial μ U).choose_spec, euler_eval U (1 + t), euler_eval U t,
      spectralPoint_add F.canonicalTopologicalData.residueCardinality_gt_one,
      Polynomial.eval_comp, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, zpow_mul, zpow_natCast]
    rw [show spectralPoint q₀ t = _ from weighted U s]

variable {E : Extension F} {m n d : ℕ}
  (X : ARep nonarchimedean (weilSubgroup F E) m)
  (Y : LRep nonarchimedean (weilSubgroup F E) n)
  (T : LRep nonarchimedean (weilSubgroup F (baseExtension F)) d)
  (I : InversionFields ψ)

/-- The inverse Weyl lambda, one induced mixed grade and one pure grade.
The same construction applies to either residual parameter. -/
def reflection : SpectralFraction q₀ (gradedMultiplier μ X Y T I) := by
  let V := GradedPair.induced F (baseExtension F) E bot_le (mixedPair X Y)
  let W := Tower.second T
  have he : gradedMultiplier μ X Y T I = fun s => ((weylLambda μ I)⁻¹ : ℂˣ).val *
      (Tower.modified μ V s * Tower.modified μ W s) := by
    funext s
    rw [gradedMultiplier, mul_inv, inv_inv, Units.val_inv_eq_inv_val, ← Tower.modified_second]
    rfl
  rw [he]
  exact ((grade μ V).mul (grade μ W)
    F.canonicalTopologicalData.residueCardinality_gt_one).scale _

end
end SpectralFraction
end Langlands.Endoscopy.CoTempered.MainDiagram
