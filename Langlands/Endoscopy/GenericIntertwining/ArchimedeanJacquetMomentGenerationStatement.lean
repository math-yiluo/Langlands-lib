import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetMomentVanishingStatement

/-! # Reduction of Jacquet continuation to the ordinary Whittaker equations -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P : ParabolicPair R} {U : Subgroup G}

/-- A positive homogeneous spanning family with triangular partners and
the infinitesimal values of the given character on its one-parameter groups. -/
structure JacquetGrading (R : RealReductiveGroup 𝔸 G) (χ : U →* ℂˣ) where
  n : ℕ
  D : R.lieAlgebra
  w : Fin n → ℤ
  X : Fin n → R.lieAlgebra
  Y : Fin n → R.lieAlgebra
  ψ : R.lieAlgebra →ₗ[ℝ] ℂ
  a : Fin n → ℝ → U
  ordered : Monotone w
  pos : ∀ i, 0 < w i
  gradeX : ∀ i, ⁅D, X i⁆ = (w i : ℝ) • X i
  gradeY : ∀ i, ⁅D, Y i⁆ = ((1 - w i : ℤ) : ℝ) • Y i
  span : ∀ k : ℤ, 0 < k → ∀ Z : R.lieAlgebra, ⁅D, Z⁆ = (k : ℝ) • Z →
    Z ∈ Submodule.span ℝ (X '' {i | w i = k})
  higher : ∀ k : ℤ, 1 < k → ∀ Z : R.lieAlgebra, ⁅D, Z⁆ = (k : ℝ) • Z → ψ Z = 0
  diag : ∀ i, ψ ⁅X i, Y i⁆ ≠ 0
  upper : ∀ i j, i < j → ψ ⁅X j, Y i⁆ = 0
  flow : ∀ i t, (a i t : G) = R.exp (t • X i)
  deriv : ∀ i, HasDerivAt (fun t => (χ (a i t) : ℂ)) (ψ (X i)) 0

/-- Duals at the shifted exponents, indexed by the unshifted convergence cone. -/
abbrev ShiftedDual (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (s : ℝ) (j : ℕ) :=
  ∀ x : P.positiveConeTranslate s,
    Dual ℂ (P.normalizedInductionSmooth σ (x.val + P.determinantShift j))

/-- Scalar continuation on a fixed cone, with eventual agreement for each profile. -/
def ShiftedContinues {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {s : ℝ} {j : ℕ}
    (t : ℝ) (L : ShiftedDual σ s j) : Prop :=
  ∀ F : P.normalizedInductionSmooth σ 0, ∃ J : P.ComplexDual → ℂ,
    (∀ p : ℂ → P.ComplexDual, ParameterLine p →
      AnalyticOnNhd ℂ (J ∘ p) (p ⁻¹' P.positiveConeTranslate t)) ∧
    ∃ r : ℝ, ∀ x : P.positiveConeTranslate s, x.val ∈ P.positiveConeTranslate r →
      J (x.val + P.determinantShift j) =
        L x (flatTransport σ 0 (x.val + P.determinantShift j) F)

/-- An invariant subspace containing the moments in each degree, with scalar
continuation on a common cone for its ordinary Whittaker families. -/
def JacquetMomentSpaces [MeasurableSpace G] (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space)
    (d : JacquetGrading R χ) (s t : ℝ) : Prop :=
  ∀ j : ℕ, ∃ W : Submodule ℂ (ShiftedDual σ s j),
    (∀ e : P.nilradicalCoeffSpace j, ∃ L ∈ W, ∀ x F,
      L x F = ∫ n : c.domain, e.val (n.val⁻¹ * c.long) * integrand c χ ω F n ∂c.μ) ∧
    (∀ Z : R.lieAlgebra, ∀ L ∈ W, (fun x : P.positiveConeTranslate s =>
      (L x).comp (indDerivative σ (x.val + P.determinantShift j) Z)) ∈ W) ∧
    (∀ L ∈ W, (∀ i x F,
      L x (indDerivative σ (x.val + P.determinantShift j) (d.X i) F) =
        d.ψ (d.X i) * L x F) → ShiftedContinues t L)

/-- A common cone for the ordinary Whittaker families in invariant moment
spaces suffices for entire continuation. -/
def JacquetMomentGeneration : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (B P : ParabolicPair R)
    {U : Subgroup G} (c : JacquetCell U) (χ : U →* ℂˣ)
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ω : Dual ℂ σ.Space)
    (d : JacquetGrading R χ) (s t : ℝ),
    GenericCell B P c χ → σ.IsUnitary → SmoothWhittaker c χ σ ω →
    (∀ x ∈ P.positiveConeTranslate s, ∀ F : P.normalizedInductionSmooth σ x,
      Integrable (integrand c χ ω F) c.μ) →
    JacquetMomentSpaces c χ σ ω d s t → ∃ Ω, EntireJacquet c χ σ ω Ω

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
