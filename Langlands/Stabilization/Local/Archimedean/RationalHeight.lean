import Langlands.Stabilization.Local.Archimedean.RationalWeightedCharacter
import Langlands.Stabilization.Local.WeightedReal.HeightLocalization

/-! # Rational weighted characters in the height variable (MW IX.5.2–3)

We use the self-dual Fourier convention of `WeightedReal.heightCoefficient`. The axis
representative is specified almost everywhere, allowing the intermediate inverses defining the
chamber traces to have exceptional values. -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Stabilization.Local.WeightedReal
open scoped ContDiff Manifold SchwartzMap

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x y z

namespace IntertwiningFamily

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {V : Type u} [AddCommGroup V] [Module ℂ V]
  {A : Type w} [Ring A] [Algebra ℂ A]

/-- The rational weighted character for a fixed tempered inducing representation, at
`λ = 2πi ⟪t, ·⟫`. The operator `T t` integrates the induced representation at this parameter. -/
def rationalAxis (R : Finset E) (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ)
    {C : Type*} [AddCommGroup C] [Module ℂ C] (T : a → C →ₗ[ℂ] A) (f : C) (t : a) : ℂ :=
  F.rationalWeightedCharacter R tr (T t f)
    (F.imag ((2 * Real.pi) • InnerProductSpace.toDual ℝ (↥a) t))

/-- The integral `J^{rat,G̃}_M̃(π̃, X, f)` of MW IX.5.2 on compact tests. -/
def rationalHeight [MeasurableSpace a] [BorelSpace a] (R : Finset E)
    (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ)
    {C : Type*} [AddCommGroup C] [Module ℂ C] (T : a → C →ₗ[ℂ] A) (f : C) (X : a) : ℂ :=
  heightCoefficient (F.rationalAxis R tr T f) X

end IntertwiningFamily

/-- Use a compact height cutoff equal to one at the projected height to evaluate the rational
weighted character of an almost compact test. -/
def extendHeight {D : Type x} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {G : Type y} [TopologicalSpace G] [ChartedSpace D G]
    {B : Type z} [NormedAddCommGroup B] [NormedSpace ℝ B] (H : G → B)
    (L : ManifoldTestFunction 𝓘(ℝ, D) G → ℂ) (b : ManifoldTestFunction 𝓘(ℝ, B) B)
    (f : almostCompact D B H) : ℂ := L (cutoffFamily D B H f b)

/-- Under height modulation, continuity, and almost everywhere agreement with a linear Schwartz
family, the rational height coefficient is Schwartz in height for compact tests. It has a unique
continuous linear extension to almost compact tests, computable with any normalized cutoff. -/
def RationalHeightStatement : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} [MeasurableSpace a] [BorelSpace a]
    {V : Type u} [AddCommGroup V] [Module ℂ V] {A : Type w} [Ring A] [Algebra ℂ A]
    {D : Type x} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    {G : Type y} [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ, D) ∞ G]
    {B : Type z} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (H : G → B) (hH : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, B) ∞ H) (p : a → B), Continuous p →
    letI := testTopology D G
    letI := almostCompactTopology D B H
    ∀ (R : Finset E) (F : IntertwiningFamily a V A) (tr : A →ₗ[ℂ] ℂ)
      (T : a → ManifoldTestFunction 𝓘(ℝ, D) G →ₗ[ℂ] A)
      (J : ManifoldTestFunction 𝓘(ℝ, D) G →ₗ[ℂ] 𝓢(↥a, ℂ)),
      (∀ f, F.rationalAxis R tr T f =ᵐ[volume] ⇑(J f)) →
      HeightModulation D H p J → (∀ X, Continuous (fun f => F.rationalHeight R tr T f X)) →
      (∀ f, Integrable (F.rationalAxis R tr T f)) ∧
      (∀ f, Set.MapsTo p (tsupport (F.rationalHeight R tr T f)) (H '' tsupport f.val)) ∧
      (∀ f, ∃ φ : 𝓢(↥a, ℂ), ∀ X, φ X = F.rationalHeight R tr T f X) ∧
      ∀ X, ∃ L : almostCompact D B H →ₗ[ℂ] ℂ, Continuous L ∧
        (∀ f, L (includeCompactTest D B hH f) = F.rationalHeight R tr T f X) ∧
        (∀ b : ManifoldTestFunction 𝓘(ℝ, B) B, b.val (p X) = 1 → ∀ f,
          extendHeight H (fun g => F.rationalHeight R tr T g X) b f = L f) ∧
        ∀ L' : almostCompact D B H →ₗ[ℂ] ℂ, Continuous L' →
          (∀ f, L' (includeCompactTest D B hH f) = F.rationalHeight R tr T f X) → L' = L

end Langlands.Stabilization.Local.Archimedean
