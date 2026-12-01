import Langlands.JacquetLanglands.DivisionMatching
import Langlands.TraceFormula.MatchingOrbitalProduct

/-!
# Local matching through a fixed isomorphism of centralizers

Matching of orbital integrals at a pair `(γ, γ')` in the sense of `MatchAt` quantifies over
all pairs of associated measures on the two centralizers. For every isomorphism of the
centralizers sending `γ` to `γ'` it therefore gives the matching `OrbitalMatchingVia` through
that isomorphism.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.JacquetLanglands

open MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.BaseChange (glCentralizer)

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  {D : Type u} [DivisionRing D] [TopologicalSpace D] [IsTopologicalRing D]
  [MeasurableSpace Dˣ] [BorelSpace Dˣ]

/-- Matching at `(γ, γ')` gives matching through every isomorphism of the centralizers that
sends `γ` to `γ'`. -/
theorem MatchAt.orbitalMatchingVia {μ : Measure (GeneralLinear n F)} {μ' : Measure Dˣ}
    {f : GeneralLinear n F → ℂ} {f' : Dˣ → ℂ} {γ : GeneralLinear n F} {γ' : Dˣ}
    (h : MatchAt μ μ' f f' γ γ') (Ψ : glCentralizer γ ≃ₜ* divisionCentralizer γ')
    (hΨ : ((Ψ ⟨γ, self_mem_glCentralizer γ⟩ : divisionCentralizer γ') : Dˣ) = γ') :
    OrbitalMatchingVia γ γ' Ψ μ μ' f f' := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  subst hmap
  have : (Measure.map Ψ μC).IsHaarMeasure := Ψ.isHaarMeasure_map μC
  exact h μC (Measure.map Ψ μC) ν ν' hν hν' ⟨Ψ, hΨ, rfl⟩

end Langlands.JacquetLanglands
