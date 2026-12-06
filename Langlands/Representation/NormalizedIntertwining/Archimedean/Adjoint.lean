import Langlands.Representation.NormalizedIntertwining.Archimedean.Normalized

/-!
# Adjoints of the archimedean normalized intertwining operators

The Hermitian interpretation of Mœglin–Waldspurger (1989), §I.1 (4), p. 607, for
`F = ℝ` and `F = ℂ`. The printed formula carries a contragredient mark on the reverse
inducing representation. With invariant Hermitian forms, the reverse operator acts on
`I(σπ, -σs̄)`, whose conjugate identifies with the corresponding contragredient-block
induction at `-σs`. Integrating the tensor product of the forms over `K = O(N)` or
`U(N)` gives the adjoint identity with `N(σ⁻¹, σπ, -σs̄)` wherever both values are
defined. Compare the sesquilinear application in §II.3, p. 647.
-/

noncomputable section

open scoped TensorProduct
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-- The function `m ↦ ∏_i v_i(m_i)` on the block Levi defined by vectors `v_i` of the
`(𝔤, K)`-modules of the blocks: the pure tensor `v_1 ⊗ ⋯ ⊗ v_m`. -/
def kFiniteProduct (π : Blocks F B) (v : ∀ i, (π i).KFinite) : B.Levi F → ℂ :=
  fun m => ∏ i, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i)

/-- The algebraic tensor product of the `(𝔤, K)`-modules of the blocks, realized on functions
on the block Levi: the span of the functions `kFiniteProduct π v`. -/
def kFiniteLeviProduct (π : Blocks F B) : Submodule ℂ (B.Levi F → ℂ) :=
  Submodule.span ℂ (Set.range (kFiniteProduct π))

/-- MW §I.1 (4) for the archimedean data `S` of `F`. Let `h_i` be invariant Hermitian forms of
the blocks: positive definite, `K`-invariant and skew under `𝔤𝔩_{N_i}(F)`. Let `H₀` and `H` be
sesquilinear forms on functions on the block Levis of `B` and `σB` with
`H₀(⊗ v_i, ⊗ w_i) = ∏_i h_i(v_i, w_i)` and `H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`, and
`μ` a Haar measure on `K`. If `A = N(σ, π, s)` and `A' = N(σ⁻¹, σπ, -σs̄)` for `ψ_a`, then
`∫_K H(g(k), (A f)(k)) dk = ∫_K H₀((A' g)(k), f(k)) dk` for all `f ∈ I(π, s)` and
`g ∈ I(σπ, -σs̄)` whose values `f(k)`, `g(k)`, `(A f)(k)`, `(A' g)(k)` lie in the algebraic
tensor products of the `(𝔤, K)`-modules. Values are slices; `A' g` is read in `I(π, -s̄)`
through its slices for the shape `B`. -/
def AdjointFor (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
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
      ∀ (s : Fin B.length → ℂ) A A',
        IsNormalizedValue S a σ π s A →
        IsNormalizedValue S a (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)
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
                (slice B s (f : Langlands.GeneralLinear N F → ℂ) k) ∂μ

/-- MW §I.1 (4) for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def AdjointStatement : Prop :=
  AdjointFor ℝ realParameterSystem ∧ AdjointFor ℂ complexParameterSystem

end Langlands.NormalizedIntertwining.Archimedean
