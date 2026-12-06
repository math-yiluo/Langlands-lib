import Langlands.Representation.NormalizedIntertwining.Archimedean.Adjoint

/-!
# The two inputs of the adjoint property of the archimedean normalized intertwining operators

Mœglin–Waldspurger (1989), §I.1 (4), p. 607, and the remark on p. 608 that (4) is immediate,
for `F = ℝ` and `F = ℂ`. The adjoint property `AdjointStatement` combines two facts:

- on a cone of convergence, the adjoint of the unnormalized integral `M(σ, π, s)` for the
  sesquilinear `K`-pairings is the integral `M(σ⁻¹, σπ, -σs̄)` of the inverse permutation, up to
  the left translation by the product of the two Weyl representatives
  (`UnnormalizedAdjointStatement`);
- for irreducible admissible unitarizable blocks `π`, `π'`, the Rankin–Selberg factors of the
  Langlands parameters of `π' × π̃` are the complex conjugates of those of `π × π̃'`, the
  `ε`-factor up to the signs of the central characters at `-1`
  (`UnitaryPairFactorConjugationStatement`).

`AdjointReductionStatement` says that they imply `AdjointStatement`. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The adjoint of the unnormalized intertwining integral over `F = ℝ` or `ℂ`. Let `μ_F` be a
Haar measure on `F`, `π_i` irreducible admissible blocks with invariant Hermitian forms `h_i`
(positive definite, `K`-invariant and skew under `𝔤𝔩_{N_i}(F)`), and `H₀`, `H` sesquilinear
forms on functions on the block Levis of `B` and `σB` with
`H₀(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)` and `H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)` on
`K`-finite vectors, and `μ` a Haar measure on `K`. Then for some real `c` the following holds
at every `s` with `c < Re(s_i - s_j)` for all `(i, j) ∈ inv(σ)`. If `A : I(π, s) → I(σπ, σs)`
is the intertwining integral of `σ` and `A' : I(σπ, -σs̄) → I(π, -s̄)` that of `σ⁻¹`, both for
`μ_F`, then `∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(t k)) dk` for all `f ∈ I(π, s)` and
`g ∈ I(σπ, -σs̄)` whose values `f(k)`, `g(k)`, `(A f)(k)`, `(A' g)(k)` at the points of `K` lie
in the algebraic tensor products of the `(𝔤, K)`-modules. Here `t = w_{σ⁻¹} w_σ` is the product
of the Weyl representatives of `σ⁻¹` (for the shape `σB`) and of `σ` (for `B`); values are
slices, and `A' g` is read through its slices for the shape `B`. -/
def UnnormalizedAdjointFor (F : Type) [RCLike F] [MeasurableSpace F] : Prop :=
  ∀ (μF : AdditiveHaarMeasure F) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (h : ∀ i, InvariantPositiveForm (π i).gkRep),
      (∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) F) (v w : (π i).KFinite),
        (h i).inner ((π i).gkLie (1 ⊗ₜ X) v) w + (h i).inner v ((π i).gkLie (1 ⊗ₜ X) w) = 0) →
    ∀ (σ : Equiv.Perm (Fin B.length))
      (H₀ : (B.Levi F → ℂ) →ₗ⋆[ℂ] (B.Levi F → ℂ) →ₗ[ℂ] ℂ)
      (H : ((permutedShape B σ).Levi F → ℂ) →ₗ⋆[ℂ] ((permutedShape B σ).Levi F → ℂ) →ₗ[ℂ] ℂ),
      (∀ v w : ∀ i, (π i).KFinite,
        H₀ (kFiniteProduct π v) (kFiniteProduct π w) = ∏ i, (h i).inner (v i) (w i)) →
      (∀ v w : ∀ i, (permutedBlocks σ π i).KFinite,
        H (kFiniteProduct (permutedBlocks σ π) v) (kFiniteProduct (permutedBlocks σ π) w) =
          ∏ i, (h (σ⁻¹ i)).inner (v i) (w i)) →
      letI : MeasurableSpace (unitaryCompact F N) := borel _
      ∀ (μ : Measure (unitaryCompact F N)), μ.IsHaarMeasure →
      ∃ c : ℝ, ∀ s : Fin B.length → ℂ,
        (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1 - s ij.2).re) →
        ∀ A A',
          IsIntertwiningIntegral μF σ π s A →
          IsIntertwiningIntegral (B := permutedShape B σ) μF σ⁻¹ (permutedBlocks σ π)
            (permutedParameter σ fun i => -star (s i)) A' →
          ∀ (f : inducedKFinite π s)
            (g : inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (s i))),
            (∀ k : unitaryCompact F N,
              slice B s (f : Langlands.GeneralLinear N F → ℂ) k ∈ kFiniteLeviProduct π ∧
              slice B (fun i => -star (s i)) (A'.1 g : Langlands.GeneralLinear N F → ℂ) k ∈
                kFiniteLeviProduct π ∧
              slice (permutedShape B σ) (permutedParameter σ s)
                  (A.1 f : Langlands.GeneralLinear N F → ℂ) k ∈
                kFiniteLeviProduct (permutedBlocks σ π) ∧
              slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
                  (g : Langlands.GeneralLinear N F → ℂ) k ∈
                kFiniteLeviProduct (permutedBlocks σ π)) →
            ∫ k : unitaryCompact F N,
                H (slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
                    (g : Langlands.GeneralLinear N F → ℂ) k)
                  (slice (permutedShape B σ) (permutedParameter σ s)
                    (A.1 f : Langlands.GeneralLinear N F → ℂ) k) ∂μ =
              ∫ k : unitaryCompact F N,
                H₀ (slice B (fun i => -star (s i)) (A'.1 g : Langlands.GeneralLinear N F → ℂ) k)
                  (slice B s (f : Langlands.GeneralLinear N F → ℂ)
                    (weylRepresentative F (permutedShape B σ)
                        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) *
                      weylRepresentative F B σ * (k : Langlands.GeneralLinear N F))) ∂μ

/-- The adjoint of the unnormalized intertwining integrals of `GL_N(ℝ)` and of `GL_N(ℂ)`. -/
def UnnormalizedAdjointStatement : Prop :=
  UnnormalizedAdjointFor ℝ ∧ UnnormalizedAdjointFor ℂ

/-- Complex conjugation of the Rankin–Selberg factors of unitary pairs, for the archimedean data
`S` of `F`. Let `b` and `b'` be irreducible admissible unitarizable blocks of `GL_n(F)` and
`GL_t(F)` on whose `K`-finite vectors `-1` acts by the scalars `c` and `c'`, with Langlands
parameters `xs`, `ys` of `b` and `xs'`, `ys'` of `b'`. Then for every `z ∈ ℂ` the conjugate of
the reciprocal `L(z̄, b' × b̃)⁻¹`, computed from `ys'` and `ys`, is `L(z, b × b̃')⁻¹`, computed from
`xs` and `xs'`, and the conjugate of `ε(z̄, b' × b̃, ψ_a)` is `c^t c'^n ε(z, b × b̃', ψ_a)`. -/
def UnitaryPairFactorConjugationFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (n t : ℕ) (b : Block F n) (b' : Block F t),
    b.IsIrreducibleAdmissible → S.IsUnitarizable b →
    b'.IsIrreducibleAdmissible → S.IsUnitarizable b' →
    ∀ c c' : ℂ, (∀ v, b.gkRep (-1) v = c • v) → (∀ v, b'.gkRep (-1) v = c' • v) →
    ∀ xs ys xs' ys' : List S.Param,
      S.IsParameter b xs → S.IsParameter b ys → S.IsParameter b' xs' → S.IsParameter b' ys' →
      ∀ z : ℂ,
        starRingEnd ℂ ((S.pairL ys' (ys.map S.dual)).denominator (starRingEnd ℂ z)) =
            (S.pairL xs (xs'.map S.dual)).denominator z ∧
          starRingEnd ℂ (S.pairEpsilon ys' (ys.map S.dual) a (starRingEnd ℂ z) : ℂ) =
            c ^ t * c' ^ n * (S.pairEpsilon xs (xs'.map S.dual) a z : ℂ)

/-- The conjugation of the Rankin–Selberg factors of unitary pairs for the real and the complex
archimedean data. -/
def UnitaryPairFactorConjugationStatement : Prop :=
  UnitaryPairFactorConjugationFor ℝ realParameterSystem ∧
    UnitaryPairFactorConjugationFor ℂ complexParameterSystem

/-- The adjoint property of the archimedean normalized operators follows from the adjoint
property of the unnormalized integrals and the conjugation of the Rankin–Selberg factors of
unitary pairs. -/
def AdjointReductionStatement : Prop :=
  UnnormalizedAdjointStatement → UnitaryPairFactorConjugationStatement → AdjointStatement

end Langlands.NormalizedIntertwining.Archimedean
