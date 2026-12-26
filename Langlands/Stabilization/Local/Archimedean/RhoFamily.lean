import Langlands.Stabilization.Local.Archimedean.RationalNormalization
import Langlands.TraceFormula.Ordinary.OutsideRootFactors
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! # The scalar family `ρ(π_λ : Λ, P̃')` of MW IX.5.4

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.5.4, printed
pp. 1067–1070. Fix `P̃ ∈ 𝓟(M̃)` and `λ ∈ 𝒜*_{M̃,ℂ}`. Every real root `e` of MW's elliptic maximal
torus whose coroot has nonzero restriction `α̌ = ě_{M̃}` contributes
`ρ_e(π_λ) = Γ₀(μ(e) + ⟨λ, α̌⟩)^{ε(e)}`, and its opposite `-e` contributes
`ρ_{-e}(π_λ) = Γ₀(-μ(e) - ⟨λ, α̌⟩)^{ε(e)}`. For `Λ ∈ i𝒜*_{M̃}`,
`ρ(π_λ : Λ, P̃') = ρ_{P|P'}(π_λ) ρ_{P|P'}(π_{λ+Λ/2})⁻¹ ρ_{P'|P}(π_{λ+Λ/2})⁻¹ ρ_{P'|P}(π_{λ+Λ})` is the
product, over the real roots `e` positive for `P̃` and negative for `P̃'`, of `c_e(⟨Λ, α̌⟩)` with
`c_e(s) = Γ₀(-x)^{ε} Γ₀(x + s/2)^{-ε} Γ₀(-x - s/2)^{-ε} Γ₀(x + s)^{ε}`, `x = μ(e) + ⟨λ, α̌⟩`,
`ε = ε(e)`. MW compute `c_e'(0) = ε(e) Γ₁(x)` and, from lemma 7.1 of their reference [3] on the
value at `0` of such a product family, obtain `ρ^{G̃}_{M̃}(π_λ)` in their formula (4).

The model is the real root-space model of `Langlands.GMFamily`: `a = 𝒜_{M̃}` inside `E`, the
roots are vectors of `E` (the inner product identifies `E` with its dual), a chamber `P̃'` is its
set `S` of positive roots, and `Λ : StrongDual ℝ a` stands for `iΛ`. The coroot of a root `e` is
`ě = (2/⟪e, e⟫) e`, and MW's `α̌ = ě_{M̃}` is its orthogonal projection `restrictedCoroot a e`
to `a`, so that `⟨iΛ, α̌⟩ = i Λ(restrictedCoroot a e) = i (2/⟪e, e⟫) Λ(e|_a)` with
`e|_a = restrictedRoot a e`. The real roots with nonzero restriction that are positive for `P̃`
form a finite set `T`; a root `e ∈ T` is negative for `P̃'` exactly when `e ∉ S`. Each `e ∈ T`
carries `N e` with `ε(e) = (-1)^{N e}` and the number `x e = μ(e) + ⟨λ, ě_{M̃}⟩` for the fixed
`λ`. The value at `Λ = 0` of a family is
`Langlands.TraceFormula.Ordinary.OutsideSplitting.coefficient`; `coefficient R a (wallProduct a J)`
is the value at `0` of the family `S ↦ ∏_{e ∈ J} [e ∉ S] Λ(e|_a)` of the Library, written with
the projected roots. -/

noncomputable section

open Complex Classical
open scoped RealInnerProductSpace
open Langlands.GMFamily Langlands.TraceFormula.Ordinary.OutsideSplitting

namespace Langlands.Stabilization.Local.Archimedean

universe v

/-- MW's `Γ₁(s) = ¼ (Γ'(s/2)/Γ(s/2) + Γ'(-s/2)/Γ(-s/2) - Γ'((1+s)/2)/Γ((1+s)/2) -
Γ'((1-s)/2)/Γ((1-s)/2))` (MW IX.5.4), with Mathlib's `Complex.digamma = Γ'/Γ`. -/
def gammaOne (s : ℂ) : ℂ :=
  (digamma (s / 2) + digamma (-s / 2) - digamma ((1 + s) / 2) - digamma ((1 - s) / 2)) / 4

/-- MW's `c_e(s) = Γ₀(-x)^{ε} Γ₀(x + s/2)^{-ε} Γ₀(-x - s/2)^{-ε} Γ₀(x + s)^{ε}` for a real root `e`
with `ε = ε(e) = (-1)^N` and `x = μ(e) + ⟨λ, α̌⟩`; it is
`ρ_{-e}(π_λ) ρ_e(π_{λ+Λ/2})⁻¹ ρ_{-e}(π_{λ+Λ/2})⁻¹ ρ_e(π_{λ+Λ})` at `s = ⟨Λ, α̌⟩`. -/
def rhoCorrection (N : ℕ) (x s : ℂ) : ℂ :=
  realRootRho N (-x) * (realRootRho N (x + s / 2))⁻¹ * (realRootRho N (-x - s / 2))⁻¹ *
    realRootRho N (x + s)

section Families

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- MW's restricted coroot `α̌ = ě_{M̃}` of a root `e`: the orthogonal projection to `a` of the
coroot `ě = (2/⟪e, e⟫) e`. -/
def restrictedCoroot (a : Submodule ℝ E) (e : E) : a :=
  restrictedRoot a ((2 / ⟪e, e⟫) • e)

/-- `ρ_{P'|P}(π_{λ+iΛ})`: the product of `ρ_e(π_{λ+iΛ}) = Γ₀(x_e + ⟨iΛ, ě_{M̃}⟩)^{ε(e)}` over the
roots `e ∈ T` (positive for `P̃`) that are not positive for the chamber `S` of `P̃'`. -/
def rhoForward (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ) (S : Finset E)
    (Λ : StrongDual ℝ a) : ℂ :=
  ∏ β ∈ T.filter (· ∉ S), realRootRho (N β) (x β + I * Λ (restrictedCoroot a β))

/-- `ρ_{P|P'}(π_{λ+iΛ})`: the product of `ρ_{-e}(π_{λ+iΛ}) = Γ₀(-x_e - ⟨iΛ, ě_{M̃}⟩)^{ε(e)}` over the
same roots `e`, whose opposites are negative for `P̃` and positive for `P̃'`. -/
def rhoBackward (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ) (S : Finset E)
    (Λ : StrongDual ℝ a) : ℂ :=
  ∏ β ∈ T.filter (· ∉ S), realRootRho (N β) (-(x β + I * Λ (restrictedCoroot a β)))

/-- MW's family `ρ(π_λ : iΛ, P̃') = ρ_{P|P'}(π_λ) ρ_{P|P'}(π_{λ+iΛ/2})⁻¹ ρ_{P'|P}(π_{λ+iΛ/2})⁻¹
ρ_{P'|P}(π_{λ+iΛ})` (IX.5.4 (2)), indexed by the chambers `S` of `a`. -/
def rhoChambers (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ) : Family a :=
  fun S Λ => rhoBackward a T N x S 0 * (rhoBackward a T N x S ((2⁻¹ : ℝ) • Λ))⁻¹ *
    (rhoForward a T N x S ((2⁻¹ : ℝ) • Λ))⁻¹ * rhoForward a T N x S Λ

/-- The face value at the Levi space `L` of the family `rhoChambers`, in the form the Library's
root-product expansion gives it: the sum over the subsets `J` of the roots of `T` that vanish on
`L` of `∏_{β ∈ J} i (2/⟪β, β⟫) ε(β) Γ₁(x_β)` times the value at `0` of the wall family of `J`
for the roots of `L`. The factor `2/⟪β, β⟫` converts the projected root of the wall family into
the restricted coroot. -/
def rhoLeviValue (R : Finset E) (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ)
    (L : Submodule ℝ E) : ℂ :=
  ∑ J ∈ (T ∩ subsystem R L).powerset,
    (∏ β ∈ J, I * ((2 / ⟪β, β⟫ : ℝ) : ℂ) * ((-1 : ℂ) ^ N β * gammaOne (x β))) *
      coefficient (subsystem R L) a (wallProduct a J)

end Families

/-- MW IX.5.4 for the family `ρ(π_λ : Λ, P̃')`:
* the product form: `ρ(π_λ : iΛ, P̃') = ∏ c_β(⟨iΛ, β̌_{M̃}⟩)` over the roots `β ∈ T` negative for
  `P̃'`, an identity of the totalized Lean values;
* `c_e(0) = 1` and `c_e'(0) = ε(e) Γ₁(x)` if `x = μ(e) + ⟨λ, α̌⟩` is not an integer;
* if every `β ∈ T` is a root with nonzero restriction to `a` and no `x β` is an integer, the face
  values of the family tend to `ρ^{L̃}_{M̃}(π_λ) = rhoLeviValue … L` (in particular they depend only
  on the Levi space `L`), `ρ^{M̃}_{M̃}(π_λ) = 1`, and the value at `0` has the root-product
  expansion `∑_{J ⊆ T} ∏_{β ∈ J} i (2/⟪β, β⟫) ε(β) Γ₁(x_β) · (value at `0` of the wall family of
  `J`)`.

This expansion is not identified with MW's printed formula (4). In rank one, with `T = {e}` and
`m` the length of the restricted coroot `restrictedCoroot a e`, it equals `-m ε(e) Γ₁(x)`, while
(4) reads `m ε(e) Γ₁(x)`. -/
def RhoFamilyStatement : Prop :=
  (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (a : Submodule ℝ E) (T : Finset E) (N : E → ℕ) (x : E → ℂ) (S : Finset E)
      (Λ : StrongDual ℝ a),
      rhoChambers a T N x S Λ =
        ∏ β ∈ T, if β ∈ S then 1 else rhoCorrection (N β) (x β) (I * Λ (restrictedCoroot a β))) ∧
  (∀ (N : ℕ) (x : ℂ), (∀ n : ℤ, x ≠ n) →
      rhoCorrection N x 0 = 1 ∧ HasDerivAt (rhoCorrection N x) ((-1 : ℂ) ^ N * gammaOne x) 0) ∧
  (∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
      ∀ (T : Finset E) (N : E → ℕ) (x : E → ℂ),
      (∀ β ∈ T, β ∈ R ∧ restrictedRoot a β ≠ 0) → (∀ β ∈ T, ∀ n : ℤ, x β ≠ n) →
        HasLimits R a (rhoChambers a T N x) (rhoLeviValue R a T N x) ∧
        rhoLeviValue R a T N x a = 1 ∧
        coefficient R a (rhoChambers a T N x) =
          ∑ J ∈ T.powerset,
            (∏ β ∈ J, I * ((2 / ⟪β, β⟫ : ℝ) : ℂ) * ((-1 : ℂ) ^ N β * gammaOne (x β))) *
              coefficient R a (wallProduct a J))

end Langlands.Stabilization.Local.Archimedean
