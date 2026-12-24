import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-! # The partial normalization of intertwining operators, MW IX.5.1

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.1, printed
pp. 1062–1065. The normalizing factor `r_{P'|P}(π_λ)` of Arthur's normalized intertwining
operators is a product over the roots in `Σ_{P'|P}(T)`: a factor `2π ⟨μ(π) + λ, α̌⟩⁻¹` for each
orbit `{α, σ(α)}` of two complex roots, where MW choose the member `α` with
`⟨μ(π), σ(α̌) - α̌⟩ ≤ 0`, and a factor `Γ_ℝ(⟨λ, α̌⟩ + N_α) Γ_ℝ(⟨λ, α̌⟩ + N_α + 1)⁻¹` for each real
root, with `N_α ∈ {0, 1}`. MW split off the transcendental part `ρ_{P'|P}(π_λ)`, the product of
`Γ₀(⟨λ, α̌⟩)^{ε(α)}` over the real roots, where `Γ₀(s) = Γ_ℝ(s) Γ_ℝ(s + 1)⁻¹` and
`ε(α) = (-1)^{N_α}`. The quotient `r^rat_{P'|P}(π_λ) = ρ_{P'|P}(π_λ)⁻¹ r_{P'|P}(π_λ)` is rational
in `λ`, and `R^rat_{P'|P}(π_λ) = ρ_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_λ) = r^rat_{P'|P}(π_λ) R_{P'|P}(π_λ)`.

`Gammaℝ` is Mathlib's `Complex.Gammaℝ s = π^{-s/2} Γ(s/2)`. The identities below are pointwise
identities between Mathlib's totalized values (`Γ` is `0` at its poles and `x⁻¹ = 0` at `x = 0`);
at points where some gamma value is a pole or a denominator vanishes they hold for these values
only. -/

noncomputable section

open Complex Real

namespace Langlands.Stabilization.Local.Archimedean

universe u w

/-- `Γ₀(s) = Γ_ℝ(s) Γ_ℝ(s + 1)⁻¹` (MW IX.5.1). -/
def gammaZero (s : ℂ) : ℂ := Gammaℝ s / Gammaℝ (s + 1)

/-- The normalizing factor of a real root `α`, `Γ_ℝ(s + N_α) Γ_ℝ(s + N_α + 1)⁻¹` at
`s = ⟨λ, α̌⟩`. -/
def realRootFactor (N : ℕ) (s : ℂ) : ℂ := Gammaℝ (s + N) / Gammaℝ (s + N + 1)

/-- MW's factor `ρ_α(π_λ) = Γ₀(⟨λ, α̌⟩)^{ε(α)}` with `ε(α) = (-1)^{N_α}`. -/
def realRootRho (N : ℕ) (s : ℂ) : ℂ := gammaZero s ^ ((-1 : ℤ) ^ N)

/-- The normalizing factor `2π ⟨μ(π) + λ, α̌⟩⁻¹` of an orbit `{α, σ(α)}` of two complex roots, at
`t = ⟨μ(π) + λ, α̌⟩` for the member `α` with `⟨μ(π), σ(α̌) - α̌⟩ ≤ 0`. -/
def complexRootFactor (t : ℂ) : ℂ := 2 * π / t

/-- The roots that enter the normalizing factor `r_{P'|P}(π_λ)`, for `λ` in a complex vector
space `V` (standing for `A*_{M,ℂ}`): finitely many real roots `α`, each with the affine function
`λ ↦ realShift α + realCoroot α λ` (that is `⟨λ, α̌⟩`, or `⟨λ₀ + λ, α̌⟩` for an induced
representation) and its integer `N α ∈ {0, 1}`, and finitely many orbits of two complex roots,
each with the affine function `λ ↦ complexShift β + complexCoroot β λ` (that is
`⟨μ(π) + λ, α̌⟩` for the member `α` of the orbit with `⟨μ(π), σ(α̌) - α̌⟩ ≤ 0`, or
`⟨μ(σ) + λ₀ + λ, α̌⟩` for an induced representation). The data carry no Galois action: the
chosen member is encoded by the supplied shift and coroot. -/
structure NormalizationData (V : Type u) [AddCommGroup V] [Module ℂ V] where
  /-- The real roots in `Σ_{P'|P}(T)`. -/
  RealRoot : Type
  [fintypeReal : Fintype RealRoot]
  realCoroot : RealRoot → V →ₗ[ℂ] ℂ
  realShift : RealRoot → ℂ
  /-- The integer `N_α`. -/
  N : RealRoot → ℕ
  N_le_one : ∀ α, N α ≤ 1
  /-- The orbits of two complex roots in `Σ_{P'|P}(T)`. -/
  ComplexOrbit : Type
  [fintypeComplex : Fintype ComplexOrbit]
  complexCoroot : ComplexOrbit → V →ₗ[ℂ] ℂ
  complexShift : ComplexOrbit → ℂ

attribute [instance] NormalizationData.fintypeReal NormalizationData.fintypeComplex

namespace NormalizationData

variable {V : Type u} [AddCommGroup V] [Module ℂ V] (D : NormalizationData V)

/-- `⟨λ, α̌⟩` for a real root `α`. -/
def realValue (α : D.RealRoot) (l : V) : ℂ := D.realShift α + D.realCoroot α l

/-- `⟨μ(π) + λ, α̌⟩` for an orbit of complex roots, `α` its member with
`⟨μ(π), σ(α̌) - α̌⟩ ≤ 0`. -/
def complexValue (β : D.ComplexOrbit) (l : V) : ℂ := D.complexShift β + D.complexCoroot β l

/-- The normalizing factor `r_{P'|P}(π_λ)`. -/
def factor (l : V) : ℂ :=
  (∏ β, complexRootFactor (D.complexValue β l)) * ∏ α, realRootFactor (D.N α) (D.realValue α l)

/-- MW's transcendental factor `ρ_{P'|P}(π_λ)`, the product of the `ρ_α(π_λ)` over the real
roots. -/
def rho (l : V) : ℂ := ∏ α, realRootRho (D.N α) (D.realValue α l)

/-- `r^rat_{P'|P}(π_λ) = ρ_{P'|P}(π_λ)⁻¹ r_{P'|P}(π_λ)`. -/
def rationalFactor (l : V) : ℂ := (D.rho l)⁻¹ * D.factor l

/-- Arthur's normalized operator `R_{P'|P}(π_λ) = r_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_λ)` of a family
`J` of operators, here of elements of a complex vector space `W`. -/
def normalization {W : Type w} [AddCommGroup W] [Module ℂ W] (J : V → W) (l : V) : W :=
  (D.factor l)⁻¹ • J l

/-- MW's partially normalized operator `R^rat_{P'|P}(π_λ) = ρ_{P'|P}(π_λ)⁻¹ J_{P'|P}(π_λ)`. -/
def partialNormalization {W : Type w} [AddCommGroup W] [Module ℂ W] (J : V → W) (l : V) : W :=
  (D.rho l)⁻¹ • J l

end NormalizationData

/-- The identities of MW IX.5.1:
* `Γ₀(s + 1) = 2π s⁻¹ Γ₀(s)⁻¹` for `s ≠ 0`;
* `r_α(π_λ) = ρ_α(π_λ) (2π ⟨λ, α̌⟩⁻¹)^{N_α}` for `N_α ≤ 1` and `⟨λ, α̌⟩ ≠ 0`;
* away from the points where some `⟨λ, α̌⟩`, `α` real, is a nonpositive integer,
  `r^rat_{P'|P}(π_λ)` is the rational expression
  `∏_β 2π ⟨μ(π) + λ, β̌⟩⁻¹ · ∏_α (2π ⟨λ, α̌⟩⁻¹)^{N_α}`;
* `R^rat_{P'|P}(π_λ) = r^rat_{P'|P}(π_λ) R_{P'|P}(π_λ)` where `r_{P'|P}(π_λ) ≠ 0`. -/
def RationalNormalizationStatement : Prop :=
  (∀ s : ℂ, s ≠ 0 → gammaZero (s + 1) = 2 * π / s * (gammaZero s)⁻¹) ∧
  (∀ N : ℕ, N ≤ 1 → ∀ s : ℂ, s ≠ 0 →
    realRootFactor N s = realRootRho N s * (2 * π / s) ^ N) ∧
  (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] (D : NormalizationData V) (l : V),
    (∀ (α : D.RealRoot) (n : ℕ), D.realValue α l ≠ -(n : ℂ)) →
    D.rationalFactor l = (∏ β, 2 * π / D.complexValue β l) *
      ∏ α, (2 * π / D.realValue α l) ^ D.N α) ∧
  (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] (D : NormalizationData V)
    {W : Type w} [AddCommGroup W] [Module ℂ W] (J : V → W) (l : V), D.factor l ≠ 0 →
    D.partialNormalization J l = D.rationalFactor l • D.normalization J l)

end Langlands.Stabilization.Local.Archimedean
