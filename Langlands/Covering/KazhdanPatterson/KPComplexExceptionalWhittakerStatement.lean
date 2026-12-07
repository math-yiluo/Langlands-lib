import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# The exceptional representations of Kazhdan and Patterson over `ℂ`

Over `F = ℂ` the `n`-fold cover of Kazhdan and Patterson splits as `GL_r(ℂ) × μ_n(ℂ)`, and the
genuine principal series `V(ω')` of §I.6 are the smooth principal series of `GL_r(ℂ)` (case 3 of
§I.6, printed pp. 100–105). This module states, for those principal series, part (c) of
Theorem I.6.4 and part (c) of Theorem I.6.5 of Kazhdan and Patterson: when `r ≤ n` and `ω` is
exceptional, the long intertwining integral is a bijection from `V(ω')` onto `V(^{w₀}ω')`, so that
`V₀(ω') = I_{w₀}(V(ω'))` is isomorphic to `V(ω')` and equal to `V(^{w₀}ω')`, and the continuous
Whittaker functionals on `V(ω')` are the multiples of the Jacquet integral `λ_I`, which is not
zero.

It defines

* `IsKPComplexExceptional m n χ`: the characters `χ i` of the diagonal entries of `GL_{m+1}(ℂ)`
  satisfy `(χ_i/χ_{i+1})^n = |·|_ℂ` for every simple root;
* `kpComplexLongIntertwiningIntegral μ f g = ∫_N f(w₀⁻¹ u g) dμ(u)` and
  `kpComplexJacquetIntegral ψ μ f = ∫_N ψ̄(u) f(w₀⁻¹ u) dμ(u)`, with `w₀` the permutation matrix of
  the longest permutation and `μ` a Haar measure on the upper unipotent subgroup `N`;
* `IsKPComplexContinuousWhittaker ψ ℓ`: `ℓ` is a Whittaker functional on the smooth principal
  series that is continuous for the seminorms `sup_{k ∈ U(m+1)} |X₁ ⋯ Xₗ f(k)|`;
* `KPComplexExceptionalWhittakerStatement`, the assertion.

The statement is not proved here.
-/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open HarmonicAnalysis (UnitaryAdditiveCharacter)

/-- Kazhdan and Patterson's exceptional condition over `ℂ` (§I.6, printed p. 104): for every simple
root `α = (i, i+1)` of `GL_{m+1}`, the root character `x ↦ ω(α^∨(x)^n)` is `|x|_ℂ = x x̄`, that is
`(χ_i(x)/χ_{i+1}(x))^n = |x|²`. -/
def IsKPComplexExceptional (m n : ℕ) (χ : ℕ → ℂˣ → ℂ) : Prop :=
  ∀ i < m, ∀ z : ℂˣ, (χ i z / χ (i + 1) z) ^ n = ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ)

variable {m : ℕ} [MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ)]

/-- The long intertwining integral `(I_{w₀} f)(g) = ∫_N f(w₀⁻¹ u g) dμ(u)` (§I.6, printed p. 101),
with `w₀` the permutation matrix of the longest permutation `Fin.revPerm`. -/
def kpComplexLongIntertwiningIntegral
    (μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ))
    (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) (g : Langlands.GeneralLinear (m + 1) ℂ) : ℂ :=
  ∫ u, f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
    (u : Langlands.GeneralLinear (m + 1) ℂ) * g) ∂μ

/-- The Jacquet integral `⟨λ_I, f⟩ = ∫_N ψ̄(∑ᵢ u_{i,i+1}) f(w₀⁻¹ u) dμ(u)` (§I.6, printed p. 104,
with `η` the identity matrix). -/
def kpComplexJacquetIntegral (ψ : UnitaryAdditiveCharacter ℂ)
    (μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ))
    (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) : ℂ :=
  ∫ u, conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) *
    f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
      (u : Langlands.GeneralLinear (m + 1) ℂ)) ∂μ

omit [MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ)] in
/-- `ℓ` is a continuous Whittaker functional on the smooth principal series of `χ`: it satisfies
`ℓ(R(u) f) = ψ(∑ᵢ u_{i,i+1}) ℓ(f)` for the right translations `R(u)` by the upper unipotent
subgroup, and it is bounded by finitely many of the seminorms
`f ↦ sup_{k ∈ U(m+1)} |X₁ ⋯ Xₗ f(k)|` of iterated right derivatives. -/
def IsKPComplexContinuousWhittaker {χ : ℕ → ℂˣ → ℂ} (ψ : UnitaryAdditiveCharacter ℂ)
    (ℓ : principalSeries ℂ (m + 1) χ →ₗ[ℂ] ℂ) : Prop :=
  (∀ (u : GeneralLinear.upperUnipotent (m + 1) ℂ) (f f' : principalSeries ℂ (m + 1) χ),
      (f' : Langlands.GeneralLinear (m + 1) ℂ → ℂ) =
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear (m + 1) ℂ)
          (u : Langlands.GeneralLinear (m + 1) ℂ) f →
      ℓ f' = ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) * ℓ f) ∧
    ∃ (S : Finset (List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ))) (C : ℝ),
      ∀ (f : principalSeries ℂ (m + 1) χ) (B : ℝ),
        (∀ Xs ∈ S, ∀ k ∈ unitaryCompact ℂ (m + 1),
          ‖iteratedRightDerivative ℂ Xs (f : Langlands.GeneralLinear (m + 1) ℂ → ℂ) k‖ ≤ B) →
        ‖ℓ f‖ ≤ C * B

omit [MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ)] in
/-- Parts (c) of Theorems I.6.4 and I.6.5 of Kazhdan and Patterson (printed pp. 104–105), for the
principal series of `GL_{m+1}(ℂ)` and `m + 1 ≤ n`. Let `χ 0, …, χ m` be continuous characters of
`ℂˣ` with `IsKPComplexExceptional m n χ`, `V` the smooth principal series `principalSeries ℂ (m+1) χ`
(normalized: `f(diag(a) u g) = ∏ χᵢ(aᵢ) |aᵢ|_ℂ^{m/2 - i} f(g)`), and `μ` a Haar measure on the
upper unipotent subgroup `N` (with its Borel structure). Then

* the long intertwining integral converges absolutely on `V` and is a bijection from `V` onto the
  principal series `principalSeries ℂ (m+1) (w₀χ)` of the reversed characters
  `(w₀χ)_i = χ_{m-i}`;
* for every nontrivial unitary character `ψ` of `ℂ`, the Jacquet integral converges absolutely on
  `V` and defines a nonzero continuous Whittaker functional, of which every continuous Whittaker
  functional on `V` is a multiple. -/
def KPComplexExceptionalWhittakerStatement : Prop :=
  ∀ (m n : ℕ), m + 1 ≤ n → ∀ χ : ℕ → ℂˣ →* ℂˣ, (∀ i, Continuous (χ i)) →
    IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)) →
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      (∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        ∀ g : Langlands.GeneralLinear (m + 1) ℂ,
          Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
            f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
              (u : Langlands.GeneralLinear (m + 1) ℂ) * g)) μ) ∧
      (∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        kpComplexLongIntertwiningIntegral μ f ∈
          principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ))) ∧
      (∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
        (∀ g, kpComplexLongIntertwiningIntegral μ f g = 0) → f = 0) ∧
      (∀ h ∈ principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ)),
        ∃ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
          kpComplexLongIntertwiningIntegral μ f = h) ∧
      ∀ ψ : UnitaryAdditiveCharacter ℂ,
        (∀ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
          Integrable (fun u : GeneralLinear.upperUnipotent (m + 1) ℂ =>
            conj ((Whittaker.standardCharacter ψ m u : ℂˣ) : ℂ) *
              f ((GeneralLinear.permutation (m + 1) ℂ Fin.revPerm)⁻¹ *
                (u : Langlands.GeneralLinear (m + 1) ℂ))) μ) ∧
        ∃ jac : principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) →ₗ[ℂ] ℂ,
          (∀ f, jac f = kpComplexJacquetIntegral ψ μ f) ∧
          IsKPComplexContinuousWhittaker ψ jac ∧ jac ≠ 0 ∧
          ∀ ℓ, IsKPComplexContinuousWhittaker ψ ℓ → ∃ c : ℂ, ℓ = c • jac

end Langlands.KazhdanPatterson
