import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence

/-!
# Majorant integrability and presentations of archimedean intertwining operators

The analytic input is integrability of continuous functions dominated by a weighted
flat section on a translated inversion cone. For principal series the presentation
existence problem has two inputs: composition for length-additive products of block
permutations, and existence for adjacent transpositions of singleton blocks. The
reductions isolate the implications from the analytic input over `ℝ` and `ℂ` with
their Borel σ-algebras. See the paired Markdown.
-/

noncomputable section

open scoped Matrix.Norms.Operator NNReal
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

/-- Integrability of the intertwining integral of a majorant over a Borel archimedean field.
For every additive Haar measure `μ`, block shape `B`, block permutation `σ` and growth
exponent `c₀`, there is a real `c` such
that for all real block exponents `λ` with `λ_i - λ_j > c` for `(i, j) ∈ inv(σ)`, every
continuous real function `Φ` on `GL_N(F)` with
`|Φ(m u k)| ≤ ∏_i |det m_i|_F^{λ_i + ρ_i} ‖m‖_H^{c₀}` for `m` in the block Levi, `u` in the unipotent
radical of the standard upper block parabolic and `k ∈ K` (`ρ_i = blockHalfExponent B.size i`,
`‖·‖_H` the Library's `unitHeight`) has integrable intertwining integrand
`x ↦ Φ(w_σ⁻¹ n(x) g)` on the coordinates of `N_σ`, for every `g`. -/
def IntertwiningMajorantIntegrabilityFor (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (c₀ : ℝ), ∃ c : ℝ, ∀ lam : Fin B.length → ℝ,
      (∀ ij ∈ permutationInversions B.length σ, c < lam ij.1 - lam ij.2) →
      ∀ Φ : Langlands.GeneralLinear N F → ℝ, Continuous Φ →
        (∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
          ∀ k ∈ unitaryCompact F N,
            |Φ (B.leviEmbedding F m * u * k)| ≤
              (∏ i, ((normalizedDeterminantAbs F (B.size i) (m i) : ℝ≥0ˣ) : ℝ) ^
                  (lam i + blockHalfExponent B.size i)) *
                unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀) →
        ∀ g : Langlands.GeneralLinear N F,
          Integrable (fun x : InversionCoordinates B σ → F =>
              Φ ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
            (Measure.pi fun _ => μ.measure)

/-- Integrability of the intertwining integrals of majorants over `ℝ` and over `ℂ`,
with their Borel σ-algebras. -/
def IntertwiningMajorantIntegrability : Prop :=
  IntertwiningMajorantIntegrabilityFor ℝ ∧ IntertwiningMajorantIntegrabilityFor ℂ

/-- Over a field with its Borel σ-algebra, the existence statement
`UnnormalizedPresentationExistenceFor F` for block shapes all of whose blocks have size one.
It asks for a presentation of `M(σ, π, ·)` for every family of irreducible admissible
blocks of `GL_1(F)`, the inducing data for the principal series of `GL_N(F)`. -/
def PrincipalSeriesPresentationExistenceFor (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N), (∀ i, B.size i = 1) →
    ∀ π : Blocks F B, (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsUnnormalizedPresentation μ σ π P

/-- For each of `ℝ` and `ℂ` with its Borel σ-algebra, the integrability of majorants implies
the existence of presentations for blocks of size one. -/
def PrincipalSeriesPresentationReduction : Prop :=
  (IntertwiningMajorantIntegrabilityFor ℝ → PrincipalSeriesPresentationExistenceFor ℝ) ∧
    (IntertwiningMajorantIntegrabilityFor ℂ → PrincipalSeriesPresentationExistenceFor ℂ)

/-- Over `F` with its Borel σ-algebra, compose presentations for any Haar measure `μ`,
block shape `B`, family `π` of irreducible admissible blocks and permutations `σ₁, σ₂`
of the blocks with `|inv(σ₁ σ₂)| = |inv(σ₁)| + |inv(σ₂)|`. Presentations of `M(σ₂, π, ·)`
and `M(σ₁, σ₂π, ·)` give a presentation of `M(σ₁ σ₂, π, ·)`. -/
def UnnormalizedPresentationCompositionFor (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ σ₁ σ₂ : Equiv.Perm (Fin B.length),
      (permutationInversions B.length (σ₁ * σ₂)).card =
          (permutationInversions B.length σ₁).card + (permutationInversions B.length σ₂).card →
      (∃ P₂ : MeromorphicFamily π (permutedBlocks σ₂ π) id (permutedParameter σ₂),
          IsUnnormalizedPresentation μ σ₂ π P₂) →
      (∃ P₁ : MeromorphicFamily (permutedBlocks σ₂ π)
            (permutedBlocks (B := permutedShape B σ₂) σ₁ (permutedBlocks σ₂ π)) id
            (permutedParameter (B := permutedShape B σ₂) σ₁),
          IsUnnormalizedPresentation (B := permutedShape B σ₂) μ σ₁ (permutedBlocks σ₂ π) P₁) →
      ∃ P : MeromorphicFamily π (permutedBlocks (σ₁ * σ₂) π) id (permutedParameter (σ₁ * σ₂)),
        IsUnnormalizedPresentation μ (σ₁ * σ₂) π P

/-- For each of `ℝ` and `ℂ` with its Borel σ-algebra, the integrability of majorants implies the
composition property of presentations. -/
def UnnormalizedPresentationComposition : Prop :=
  (IntertwiningMajorantIntegrabilityFor ℝ → UnnormalizedPresentationCompositionFor ℝ) ∧
    (IntertwiningMajorantIntegrabilityFor ℂ → UnnormalizedPresentationCompositionFor ℂ)

/-- The principal-series existence proposition for adjacent indices `i`, `j = i + 1`
over `F` with its Borel σ-algebra.
It asks for a presentation of `M((i j), π, ·)` for every additive Haar measure and family of
irreducible admissible singleton blocks. -/
def PrincipalSeriesSimplePresentationFor (F : Type) [RCLike F] [MeasurableSpace F]
    [BorelSpace F] : Prop :=
  ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N), (∀ i, B.size i = 1) →
    ∀ π : Blocks F B, (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ i j : Fin B.length, i.val + 1 = j.val →
      ∃ P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
          (permutedParameter (Equiv.swap i j)),
        IsUnnormalizedPresentation μ (Equiv.swap i j) π P

/-- For each of `ℝ` and `ℂ` with its Borel σ-algebra, the integrability of majorants implies the
existence of presentations for blocks of size one and simple transpositions. -/
def PrincipalSeriesSimplePresentationReduction : Prop :=
  (IntertwiningMajorantIntegrabilityFor ℝ → PrincipalSeriesSimplePresentationFor ℝ) ∧
    (IntertwiningMajorantIntegrabilityFor ℂ → PrincipalSeriesSimplePresentationFor ℂ)

end Langlands.NormalizedIntertwining.Archimedean
