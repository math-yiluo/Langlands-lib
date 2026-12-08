import Langlands.Representation.Archimedean.RealBlockMultiplierAnalytic
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights

/-! # Meromorphic numerators on fixed spaces of sections -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.Archimedean.RealBlockMultiplierAnalytic

variable {F : Type} [RCLike F] {N : ℕ} {B B' : BlockShape N} {ι : Type} [Fintype ι]
  {π : Blocks F B} {π' : Blocks F B'}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The numerator transported to fixed spaces of induced sections by keeping the
compact restrictions fixed. -/
def MeromorphicFamily.transportedNumerator (P : MeromorphicFamily π π' θ θ')
    (s : Fin B.length → ℂ) (s' : Fin B'.length → ℂ) (t : ι → ℂ) :
    inducedKFinite π s →ₗ[ℂ] inducedKFinite π' s' :=
  (changeExponents B' π' (θ' t) s').comp
    ((P.num t).1.comp (changeExponents B π s (θ t)))

/-- A transported numerator has finite-dimensional range on each section and is
weakly analytic along entire parameter curves. -/
def CompactNumeratorTransportStatement : Prop :=
  ∀ (P : MeromorphicFamily π π' θ θ') (s : Fin B.length → ℂ) (s' : Fin B'.length → ℂ)
    (f : inducedKFinite π s),
    (∀ i, IsAdmissibleGKModule (π' i).gkRep) →
    (∃ L : Submodule ℂ (inducedKFinite π' s'), FiniteDimensional ℂ L ∧
      ∀ t, P.transportedNumerator s s' t f ∈ L) ∧
    (∀ (u : ℂ → ι → ℂ), Differentiable ℂ u → ∀ z₀ : ℂ,
      IsWeaklyAnalyticAt (fun z => P.transportedNumerator s s' (u z) f) z₀)

end Langlands.NormalizedIntertwining.Archimedean
