import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity

/-!
# Restricting a presentation that is regular at a point
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
  {ι κ : Type} [Fintype ι] [Fintype κ]
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The composite of a presentation with an entire parameter map `θ₀`, defined when the
denominator does not vanish identically along `θ₀`. -/
def MeromorphicFamily.pullback (P : MeromorphicFamily π π' θ θ') (θ₀ : (κ → ℂ) → ι → ℂ)
    (hθ₀ : Differentiable ℂ θ₀) (h : ∃ t, P.den (θ₀ t) ≠ 0) :
    MeromorphicFamily π π' (fun t => θ (θ₀ t)) (fun t => θ' (θ₀ t)) where
  den t := P.den (θ₀ t)
  den_differentiable := P.den_differentiable.comp hθ₀
  den_ne_zero := h
  chartNumerator t := P.chartNumerator (θ₀ t)
  chartNumerator_differentiable φ k m := (P.chartNumerator_differentiable φ k m).comp hθ₀
  num t := P.num (θ₀ t)
  chart t f := P.chart (θ₀ t) f

/-- If a presentation with property `IsP` is regular at `θ₀ t` for an entire parameter map
`θ₀`, the family restricted along `θ₀` is holomorphic at `t`, with the same value. -/
theorem exists_restricted_regular (IsP : MeromorphicFamily π π' θ θ' → Prop)
    (θ₀ : (κ → ℂ) → ι → ℂ) (hθ₀ : Differentiable ℂ θ₀) (P : MeromorphicFamily π π' θ θ')
    (hP : IsP P) (t : κ → ℂ) (hreg : P.den (θ₀ t) ≠ 0) :
    ∃ Q, IsRestrictedPresentation IsP θ₀ Q ∧ Q.den t ≠ 0 ∧ Q.value t = P.value (θ₀ t) := by
  refine ⟨P.pullback θ₀ hθ₀ ⟨t, hreg⟩, ⟨P, hP, hθ₀.continuous, ?_, fun _ => rfl⟩, hreg, rfl⟩
  exact dense_ne_zero_of_differentiable (P.den_differentiable.comp hθ₀) ⟨t, hreg⟩

end Langlands.NormalizedIntertwining.Archimedean
