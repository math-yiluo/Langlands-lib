import Langlands.Endoscopy.GenericIntertwining.InversionSign
import Langlands.Endoscopy.GenericIntertwining.InducedPairFactorsProof
import Langlands.LocalFactor.CommonClosureSpectralAnalyticProof

/-! # The two classical grades from Weil–Deligne pairs -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureGammaAnalytic Langlands.LocalFactor.NonabelianSystem
open scoped Topology

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A continuous pair with the two Euler denominators nonzero at one. -/
structure RegularPair (Φ : GeometricFrobenius F E) where
  A : Pair.{u,v} F E
  cont : A.toFiniteRepresentation.IsContinuous
  regular : pairDenominator F E A Φ 1 ≠ 0
  dual : pairDenominator F E (WeilDeligneRepresentation.dual A) Φ 1 ≠ 0

namespace RegularPair

variable (Φ : GeometricFrobenius F E)

def euler (A : Pair.{u,v} F E) (h : pairDenominator F E A Φ 1 ≠ 0) : RegularL where
  L := ⟨pairDenominator F E A Φ,
    fun s => (analyticAt_spectralDenominator _ _ _ s).differentiableAt, 1, h⟩
  regular := h

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ) (a : RegularPair.{u,v} F E Φ)

/-- The actual Euler denominators and the full epsilon including the
quotient on inertia invariants. -/
def factor : GradedFactor where
  L := euler F E Φ a.A a.regular
  dual := euler F E Φ _ a.dual
  eps := ⟨conditionalEpsilonValue F e ε hε E ψ μ.val a.A a.cont Φ,
    fun s => (conditionalEpsilonValue_analyticAt F e ε hε E ψ μ.val a.A a.cont Φ s
      (commonClosureSpectralAnalytic F e ε hε E ψ μ.val _ s)).differentiableAt⟩

theorem gamma (s : ℂ) : (factor F E Φ e ε hε ψ μ a).gamma s =
    gammaExpression F e ε hε E ψ μ.val a.A a.cont Φ s := rfl

def first : GradedPair.{u,v} F E := ⟨1, by decide, a.A, a.cont⟩

end RegularPair

/-- Parameters for the tensor grade over `L` and the second grade over `E`.
The field labels in `roots` are for the reduced inversion roots. -/
structure PairMaximal where
  L : InversionField F E
  Φ : GeometricFrobenius F E
  Ψ : GeometricFrobenius F L.val
  tensor : RegularPair.{u,v} F L.val Ψ
  second : RegularPair.{u,v} F E Φ
  k : ℕ
  n₀ : ℕ
  dim : tensor.A.toFiniteRepresentation.rank = k * n₀
  roots : List (RankOneFields (InversionField F E))

namespace PairMaximal

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
  (ν : ∀ k : InversionField F E, SelfDualMeasure F k.val
    (traceCharacter F E k.val k.property ψ)) (x : PairMaximal.{u,v} F E)

/-- The first constituent on the ground field, before undoing induction. -/
def first : GradedPair.{u,v} F E :=
  GradedPair.induced F E x.L.val x.L.property (x.tensor.first F x.L.val x.Ψ)

/-- The adjoint factors formed on the ground field with the two argument shifts. -/
def line (d : ℂ) : ArthurLine (InversionField F E) where
  roots := x.roots
  L z t := (pairDenominator F E (first F E x).pair x.Φ (t + d * z) *
    pairDenominator F E x.second.A x.Φ (t + 2 * (d * z)))⁻¹
  epsilon z t := (GradedPair.epsilon F E e ε hε ψ μ x.Φ (first F E x) (t + d * z) : ℂ) *
    (conditionalEpsilonValue F e ε hε E ψ μ.val x.second.A x.second.cont x.Φ
      (t + 2 * (d * z)) : ℂ)

/-- The two gamma functions on the ground field in adjoint order. -/
def grades : List ShahidiGrade :=
  [⟨1, by decide, gammaExpression F e ε hε E ψ μ.val (first F E x).pair (first F E x).cont x.Φ⟩,
   ⟨2, by decide, gammaExpression F e ε hε E ψ μ.val x.second.A x.second.cont x.Φ⟩]

/-- Spectral data after moving the tensor constituent to its field of definition. -/
def maximal : ClassicalMaximal where
  tensor := x.tensor.factor F x.L.val x.Ψ e ε hε
    (traceCharacter F E x.L.val x.L.property ψ) (ν x.L)
  second := x.second.factor F E x.Φ e ε hε ψ μ
  k := x.k
  n₀ := x.n₀
  extension := InversionField.constants F E e ε hε ψ μ ν x.L
  weyl := (x.roots.map (RankOneFields.factor (InversionField.constants F E e ε hε ψ μ ν))).prod

variable (d : ℂ) (hd : d ≠ 0)

/-- The tensor gamma picks up exactly the extension constant to the
power `k * n₀`. The grading is applied after induction. -/
theorem shahidi : (line F E e ε hε ψ μ x d).shahidi
    (InversionField.constants F E e ε hε ψ μ ν) (grades F E e ε hε ψ μ x) d =ᶠ[𝓝[≠] 0]
      ((maximal F E e ε hε ψ μ ν x).step d hd).coefficient := by
  unfold grades
  apply ArthurLine.shahidi_maximal _ _ 1 d hd
  · rw [one_mul]; rfl
  · filter_upwards with z
    have hg := GradedPair.gamma_induced F E x.L.val x.L.property e ε hε ψ μ (ν x.L)
      x.Φ x.Ψ (Inductive.systemInductionCorrection F) inducedPairFactors
      (x.tensor.first F x.L.val x.Ψ) (d * z)
    change gammaExpression _ _ _ _ _ _ _ _ _ _ ((↑(1 : ℕ) : ℂ) * (d * z)) =
      _ ^ x.tensor.A.toFiniteRepresentation.rank *
        gammaExpression _ _ _ _ _ _ _ _ _ _ ((↑(1 : ℕ) : ℂ) * (d * z)) at hg
    rw [Nat.cast_one, one_mul, x.dim] at hg
    rw [Units.val_one, one_mul, ClassicalMaximal.lambda₀, Units.val_pow_eq_pow_val]
    exact hg
  · exact Eventually.of_forall fun _ => rfl

theorem L_shift (z t : ℂ) : (line F E e ε hε ψ μ x d).L z t =
    (pairDenominator F x.L.val x.tensor.A x.Ψ (t + d * z) *
      pairDenominator F E x.second.A x.Φ (t + 2 * (d * z)))⁻¹ := by
  have ht := (inducedPairFactors F E x.L.val x.L.property x.tensor.A x.tensor.cont
    x.Φ x.Ψ (t + d * z)).1
  change pairDenominator F E (first F E x).pair x.Φ (t + d * z) = _ at ht
  unfold line
  dsimp only
  rw [ht]

theorem eps_shift (z : ℂ) : (line F E e ε hε ψ μ x d).epsilon z 0 =
    (↑(((maximal F E e ε hε ψ μ ν x).step d hd).epsilon.val z) : ℂ) := by
  have he := GradedPair.epsilon_induced F E x.L.val x.L.property e ε hε ψ μ (ν x.L)
    x.Φ x.Ψ (Inductive.systemInductionCorrection F) inducedPairFactors
    (x.tensor.first F x.L.val x.Ψ) (d * z)
  change GradedPair.epsilon F E e ε hε ψ μ x.Φ (first F E x) (d * z) =
    _ ^ x.tensor.A.toFiniteRepresentation.rank * _ at he
  rw [x.dim] at he
  simp only [line, zero_add, he, ClassicalMaximal.step, GradedFactor.step,
    SpectralStep.mul, SpectralStep.atom, SpectralEpsilon.scale, one_mul, Units.val_mul,
    mul_assoc (2 : ℂ)]
  rfl

/-- The independent comparisons of Weyl, Euler and epsilon data give a
match for the actual Arthur scalar. -/
theorem matches_step : (line F E e ε hε ψ μ x d).Matches
    (InversionField.constants F E e ε hε ψ μ ν)
    ((maximal F E e ε hε ψ μ ν x).step d hd) 1 where
  weyl := by
    simp only [ClassicalMaximal.step, SpectralStep.mul, GradedFactor.step,
      SpectralStep.atom, one_mul, mul_one]
    rfl
  L₀ := by
    filter_upwards with z
    rw [L_shift, zero_add, zero_add, ← mul_assoc (2 : ℂ)]
    rfl
  L₁ := by
    filter_upwards with z
    rw [L_shift, ← mul_assoc (2 : ℂ)]
    rfl
  eps := by
    filter_upwards with z
    rw [Units.val_one, one_mul, eps_shift F E e ε hε ψ μ ν x d hd]

include hd in
/-- The local coefficient times the unexpanded Arthur scalar has the
two-grade ratio as its limit, including when either factor is singular. -/
theorem product_limit :
    Tendsto ((line F E e ε hε ψ μ x d).shahidi (InversionField.constants F E e ε hε ψ μ ν)
        (grades F E e ε hε ψ μ x) d *
      (line F E e ε hε ψ μ x d).scalar (InversionField.constants F E e ε hε ψ μ ν))
      (𝓝[≠] 0) (𝓝 ((maximal F E e ε hε ψ μ ν x).ratio : ℂ)) :=
  ((maximal F E e ε hε ψ μ ν x).product_limit d hd).congr'
    ((shahidi F E e ε hε ψ μ ν x d hd).mul (matches_step F E e ε hε ψ μ ν x d hd).scalar).symm

end PairMaximal

end Langlands.Endoscopy.GenericIntertwining
