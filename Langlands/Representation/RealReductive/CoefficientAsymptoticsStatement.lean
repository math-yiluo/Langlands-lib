import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement
import Langlands.Representation.RealReductive.SphericalFunction
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Asymptotics of centre-finite, `K`-bifinite smooth functions

Casselman–Miličić 1982, Theorems 5.6, 6.2, 7.1 and 7.5, and Langlands 1973, §4,
equations (4.3)–(4.4). The exponents are normalized using `exp ((ν - ρ)(H))`
in the positive chamber.
-/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal Manifold TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A smooth function with finite-dimensional orbit under the right differential action of
the enveloping-algebra centre. The action is realized on a submodule of smooth functions. -/
def IsEnvelopingCenterFiniteFunction (R : RealReductiveGroup 𝔸 G) (f : G → ℂ) : Prop :=
  letI := moduleNormedRing 𝔸
  letI := moduleNormedAlgebra 𝔸
  letI := R.expChartedSpace
  ∃ (V : Submodule ℂ (G → ℂ)) (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
      (v : V),
    (v : G → ℂ) = f ∧
    (∀ w : V, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (w : G → ℂ)) ∧
    (∀ (X : R.lieAlgebra) (w : V) (g : G),
      (d ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
        deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0) ∧
    IsEnvelopingCenterFinite R d v

/-- Finiteness of the complex span of left and right translates by the maximal compact. -/
def IsKBifiniteFunction (R : RealReductiveGroup 𝔸 G) (f : G → ℂ) : Prop :=
  FiniteDimensional ℂ (Submodule.span ℂ
    (Set.range fun k : R.maximalCompact × R.maximalCompact =>
      fun g => f ((k.1 : G) * g * (k.2 : G))))

namespace ParabolicPair

variable (P : ParabolicPair R)

/-- Strict positivity for every positive restricted root. -/
def openPositiveChamber : Set P.splitPart :=
  {H | ∀ α ∈ P.positiveRoots, 0 < α H}

/-- Nonnegativity for every positive restricted root. -/
def closedPositiveChamber : Set P.splitPart :=
  {H | ∀ α ∈ P.positiveRoots, 0 ≤ α H}

/-- When `P₀` is minimal, `P` is standard relative to `P₀` if its split part lies in
`𝔞₀` and its regular element selects a face of the closed positive chamber. -/
structure StandardFace (P₀ P : ParabolicPair R) where
  splitPart_le : P.splitPart ≤ P₀.splitPart
  regular_mem : ⟨P.regular, splitPart_le P.regular_mem⟩ ∈ P₀.closedPositiveChamber

/-- The inclusion of the split component of a standard parabolic in the minimal one. -/
def StandardFace.inclusion {P₀ P : ParabolicPair R} (h : P₀.StandardFace P) :
    P.splitPart →ₗ[ℝ] P₀.splitPart :=
  Submodule.inclusion h.splitPart_le

/-- Restriction of a normalized exponent to the split component of a standard parabolic. -/
def StandardFace.restrictExponent {P₀ P : ParabolicPair R} (h : P₀.StandardFace P)
    (ν : P₀.ComplexDual) : P.ComplexDual :=
  (show P₀.splitPart →ₗ[ℝ] ℂ from ν).comp h.inclusion

end ParabolicPair

/-- The coefficient polynomials of one normalized expansion, with a uniform degree bound.
`X` parametrizes the arguments other than the variable in the split component. -/
structure CoefficientExpansion (P : ParabolicPair R) (X : Type x) where
  polynomial : P.ComplexDual → X → MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ
  degreeBound : ℕ
  totalDegree_le : ∀ ν a, (polynomial ν a).totalDegree ≤ degreeBound

namespace CoefficientExpansion

variable {P₀ P : ParabolicPair R} {X : Type x} (E : CoefficientExpansion P X)

/-- Evaluation at the real coordinates of a split variable. -/
def coefficient (ν : P.ComplexDual) (a : X) (H : P.splitPart) : ℂ :=
  (E.polynomial ν a).eval fun i => Complex.ofReal ((Module.finBasis ℝ P.splitPart).repr H i)

/-- A full term, including the normalization by the half-sum of positive roots. -/
def term (ν : P.ComplexDual) (a : X) (H : P.splitPart) : ℂ :=
  E.coefficient ν a H * Complex.exp (ν H - (P.rho H : ℂ))

/-- Exponents with a nonzero coefficient at some argument. -/
def exponents : Set P.ComplexDual :=
  {ν | ∃ a H, E.coefficient ν a H ≠ 0}

/-- Exponents maximal under addition of nonzero sums of positive restricted roots. -/
def leadingExponents : Set P.ComplexDual :=
  {ν ∈ E.exponents | ∀ η ∈ AddSubmonoid.closure P.positiveRoots, η ≠ 0 →
    ν + ParabolicPair.ComplexDual.ofReal (P := P) η ∉ E.exponents}

/-- There are finitely many leading exponents, and each exponent is a leading exponent
minus a sum of positive restricted roots. -/
def HasFiniteLeadingExponents : Prop :=
  E.leadingExponents.Finite ∧
  ∀ ν ∈ E.exponents, ∃ μ ∈ E.leadingExponents,
    ∃ η ∈ AddSubmonoid.closure P.positiveRoots,
      ν = μ - ParabolicPair.ComplexDual.ofReal (P := P) η

/-- The full expansion on the open minimal chamber, for every pair of compact factors. -/
def IsChamberExpansion
    (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) (f : G → ℂ) : Prop :=
  ∀ H ∈ P.openPositiveChamber, ∀ k : R.maximalCompact × R.maximalCompact,
    Summable (fun ν => ‖E.term ν k H‖) ∧
    HasSum (fun ν => E.term ν k H) (f ((k.1 : G) * (P.splitPartExp H : G) * (k.2 : G)))

/-- The expansion in the split direction of a parabolic, for fixed compact and zero Levi
factors, sufficiently far from the walls of its open chamber. -/
def IsFaceExpansion
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : G → ℂ) : Prop :=
  ∀ k₁ : R.maximalCompact, ∀ m : P.zeroLeviSubgroup, ∀ k₂ : R.maximalCompact,
    ∃ r : ℝ, 0 ≤ r ∧
      ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, r < α H) →
        Summable (fun ν => ‖E.term ν (k₁, m, k₂) H‖) ∧
        HasSum (fun ν => E.term ν (k₁, m, k₂) H)
          (f ((k₁ : G) * (P.splitPartExp H : G) * (m : G) * (k₂ : G)))

/-- The face expansion is obtained by grouping the full expansion by restriction of
exponents, evaluated in the orthogonal split and Levi coordinates on the open chamber. -/
def IsRegrouping
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (h : P₀.StandardFace P)
    (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact)) : Prop :=
  E.exponents = h.restrictExponent '' E₀.exponents ∧
  ∀ (H : P.splitPart) (T : P₀.splitPart), P.splitProj (T : 𝔸) = 0 →
    h.inclusion H + T ∈ P₀.openPositiveChamber →
    ∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
      (m : G) = (P₀.splitPartExp T : G) →
      ∀ μ : P.ComplexDual,
        HasSum
          (fun ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ} =>
            E₀.term ν.1 (k₁, k₂) (h.inclusion H + T))
          (E.term μ (k₁, m, k₂) H)

/-- The leading exponents characterize bounds by an exponential times a polynomial,
uniformly for both compact factors and on the whole closed chamber. -/
def GrowthCriterion
    (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) (f : G → ℂ) : Prop :=
  ∀ η : Module.Dual ℝ P.splitPart,
    (∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
      (ν H).re - P.rho H ≤ η H) ↔
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧
      ∀ H ∈ P.closedPositiveChamber, ∀ k₁ k₂ : R.maximalCompact,
        ‖f ((k₁ : G) * (P.splitPartExp H : G) * (k₂ : G))‖ ≤
          C * (1 + R.cartanLength (P.splitPartExp H : G)) ^ N * Real.exp (η H)

/-- For a function with a unitary character of the split centre, the strict leading-exponent
inequalities on the noncentral closed-chamber rays characterize `Lᵖ` on `⁰G`. -/
def IntegrabilityCriterion
    (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) (f : G → ℂ) : Prop :=
  (∃ χ : R.splitComponent →* ℂˣ, Continuous χ ∧ (∀ a, ‖(χ a : ℂ)‖ = 1) ∧
    ∀ (a : R.splitComponent) (g : G), f ((a : G) * g) = (χ a : ℂ) * f g) →
  ∀ (p : ℝ), 1 ≤ p →
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
    (MemLp (fun g : R.zeroGroup => f (g : G)) (ENNReal.ofReal p) μ ↔
      ∀ ν ∈ E.leadingExponents, ∀ H ∈ P.closedPositiveChamber,
        (∃ α ∈ P.positiveRoots, 0 < α H) →
        (ν H).re < (1 - 2 / p) * P.rho H)

end CoefficientExpansion

/-- Existence of normalized expansions on the minimal chamber and its standard faces,
together with the closed-chamber growth and `Lᵖ` criteria. -/
def CoefficientAsymptoticsStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ (P₀ : ParabolicPair R), P₀.IsMinimal →
    ∀ f : G → ℂ, IsEnvelopingCenterFiniteFunction R f → IsKBifiniteFunction R f →
      ∃ E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact),
        E₀.IsChamberExpansion f ∧ E₀.HasFiniteLeadingExponents ∧
        E₀.GrowthCriterion f ∧ E₀.IntegrabilityCriterion f ∧
        ∀ (P : ParabolicPair R) (h : P₀.StandardFace P),
          ∃ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
            E.IsFaceExpansion f ∧ E.HasFiniteLeadingExponents ∧ E.IsRegrouping h E₀

end Langlands.RealReductive
