import Langlands.Global.Factors.HeckeFunctionalEquationStatement

/-!
# The completed L-function of a Hecke character

`HeckeCharacter.IsCompletedLFunction χ Λ` says that `Λ : ℂ → ℂ` is the completed L-function
`s ↦ L(χ‖·‖^s) = ∏_v L_v(χ_v‖·‖_v^s)` of the Hecke character `χ`, in the normalization of
`HeckeGlobalFunctionalEquationStatement`: `Λ` is meromorphic on `ℂ`, and on a right half-plane the
Euler product of the finite local factors converges to `Λ s` times the product of the
denominators of the archimedean local factors of `χ`. See the paired Markdown for the
normalizations and the uniqueness of `Λ` away from a discrete set.
-/

noncomputable section

universe u

namespace Langlands.Global

open NumberField HeckeFunctionalEquation

variable {K : Type u} [Field K] [NumberField K]

/-- `Λ` is the completed L-function `s ↦ L(χ‖·‖^s)` of the Hecke character `χ`: it is meromorphic
on `ℂ`, and for presentations `dR`, `dC` of the archimedean components of `χ` and some `σ₀`, for
`Re s > σ₀` the product over the finite places of the local factors
`LocalFactor.PadicAbelian.lFactor` of `χ` at `s` converges to `Λ s` times the product of the
denominators of the archimedean local factors of `χ` at `s`. -/
def HeckeCharacter.IsCompletedLFunction (χ : HeckeCharacter K) (Λ : ℂ → ℂ) : Prop := by
  classical
  exact MeromorphicOn Λ Set.univ ∧
    ∃ (σ₀ : ℝ) (dR : {v : InfinitePlace K // v.IsReal} → LocalFactor.Archimedean.RealCharacterData)
      (dC : {v : InfinitePlace K // v.IsComplex} → LocalFactor.Archimedean.ComplexCharacterData),
      (∀ v, IsRealCharacterPresentation v.2 (χ.infiniteComponent v.1) (dR v)) ∧
      (∀ v, IsComplexCharacterPresentation v.2 (χ.infiniteComponent v.1) (dC v)) ∧
      ∀ s : ℂ, σ₀ < s.re →
        HasProd (fun v : FinitePlace K =>
            LocalFactor.PadicAbelian.lFactor (CompletionPadic.topologicalData v)
              (χ.finiteComponent v) s)
          (Λ s * ((∏ v, (dR v).lFactor.denominator s) * ∏ v, (dC v).lFactor.denominator s))

end Langlands.Global
