import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFunctionalEquationStatement

/-!
# The functional equation of the Jacquet integral of `GL_r(ℂ)` for a simple reflection

The case of a simple reflection `σ = (i i+1)` of Theorem I.6.6 of Kazhdan and Patterson (printed
p. 105) over `ℂ`, in the conventions of the module `KPComplexJacquetFunctionalEquationStatement`,
for entire continuations of the Jacquet integral.

It defines `IsKPComplexEntireJacquetContinuation k Λ`: `Λ s` is a linear form for every `s ∈ ℂ^r`
and, for every flat family `F` for `k`, the function `s ↦ Λ s (F s)` is entire on `ℂ^r` and equals
the Jacquet integral `kpComplexCoordinateJacquetIntegral (F s)` at every dominant `s`.

The statement `KPComplexSimpleJacquetFunctionalEquationStatement` is the fourth assertion of
`KPComplexJacquetFunctionalEquationStatement` for the transposition `σ = Equiv.swap i j` with
`j = i + 1` and for entire continuations `Λ`, `Λ'`: for every flat family `F` for `k` whose member
at `0` is `U(r)`-finite there is a nonempty open subset `W` of `kpComplexIntertwiningRegion σ`, the
set of `s` with `Re(sᵢ - sⱼ) > 0`, on which
`Λ'(s ∘ σ⁻¹)(I_σ (F s)) = kpComplexJacquetFactor σ k s · Λ s (F s)`.
Here `kpComplexJacquetFactor σ k s` is the single factor
`(-1)^{kᵢ} ε(kᵢ - kⱼ)⁻¹ L(kᵢ - kⱼ, sᵢ - sⱼ) / L(kⱼ - kᵢ, 1 - (sᵢ - sⱼ))` of the root `(i, j)`.

Kazhdan and Patterson present the theorem as a reformulation of known results, with only a remark
on its proof, and cite H. Jacquet, *Fonctions de Whittaker associées aux groupes de Chevalley*,
Bull. Soc. Math. France 95 (1967), and F. Shahidi, Compositio Math. 37 (1978) and Duke Math. J. 47
(1980). The identity is required only on a nonempty open subset of the region and only for entire
continuations; the expected derivation of the general case extends it by the identity theorem.
The expected proof reduces the case of a simple reflection
through the Levi subgroup of type `(1, …, 2, …, 1)` to `GL_2(ℂ)`, where the factor comes from
J. Tate's local functional equation (*Number theoretic background*, 1979, (3.2.1) and (3.2.5)) for
the character `χᵢ/χⱼ`.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean

/-- `Λ` is an entire continuation of the Jacquet integral in the flat families for `k`: for every
flat family `F`, the function `s ↦ Λ s (F s)` is complex differentiable on all of `ℂ^r` and equals
the Jacquet integral `kpComplexCoordinateJacquetIntegral (F s)` at every dominant `s`. -/
def IsKPComplexEntireJacquetContinuation {r : ℕ} (k : Fin r → ℤ)
    (Λ : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ, IsKPComplexFlatFamily k F →
    Differentiable ℂ (fun s => Λ s (F s)) ∧
      ∀ s ∈ kpComplexDominantRegion r, Λ s (F s) = kpComplexCoordinateJacquetIntegral (F s)

/-- **The functional equation for a simple reflection.** For every `r`, every `k ∈ ℤ^r`, every
`i, j < r` with `j = i + 1` and `σ = Equiv.swap i j`, all entire continuations `Λ` for `k` and `Λ'`
for `k ∘ σ⁻¹`, and every flat family `F` for `k` whose member at `0` is `U(r)`-finite, there is a
nonempty open `W ⊆ kpComplexIntertwiningRegion σ` with
`Λ'(s ∘ σ⁻¹)(I_σ (F s)) = kpComplexJacquetFactor σ k s · Λ s (F s)` for all `s ∈ W`. -/
def KPComplexSimpleJacquetFunctionalEquationStatement : Prop :=
  ∀ (r : ℕ) (k : Fin r → ℤ) (i j : Fin r), (j : ℕ) = i + 1 →
    ∀ Λ Λ', IsKPComplexEntireJacquetContinuation k Λ →
      IsKPComplexEntireJacquetContinuation (k ∘ (Equiv.swap i j).symm) Λ' →
      ∀ F, IsKPComplexFlatFamily k F →
        F 0 ∈ kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k 0))
            (unitaryCompact ℂ r) →
          ∃ W : Set (Fin r → ℂ), IsOpen W ∧ W.Nonempty ∧
            W ⊆ kpComplexIntertwiningRegion (Equiv.swap i j) ∧
            ∀ s ∈ W, Λ' (s ∘ (Equiv.swap i j).symm)
                (kpComplexIntertwiningIntegral (Equiv.swap i j) (F s)) =
              kpComplexJacquetFactor (Equiv.swap i j) k s * Λ s (F s)

end Langlands.KazhdanPatterson
