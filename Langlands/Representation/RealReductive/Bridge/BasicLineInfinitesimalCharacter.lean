import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement

/-! # Infinitesimal characters of basic representations along a line

Along a line `ν₀ + s α` (`α ≠ 0`) of continuous parameters, the basic representations
`π_{δ, ν₀ + s α}` have infinitesimal characters, and some element `z` of the centre of the
enveloping algebra acts through a nonconstant polynomial in `s`. -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Along every line `ν₀ + s α` with `α ≠ 0` of continuous parameters of basic data `(P, δ)`,
the Harish-Chandra spaces of `π_{δ, ν₀ + s α}` have infinitesimal characters `ξ_s`, and there
are a central element `z` and a nonconstant polynomial `p` with `ξ_s z = p s` for every `s`. -/
def BasicLinePolynomialInfinitesimalCharacter (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν₀ α : P.ComplexDual), P.IsBasicData δ ν₀ → α ≠ 0 →
    ∃ (z : R.envelopingCenter) (p : Polynomial ℂ), 0 < p.natDegree ∧
      ∀ s : ℂ, ∃ ξ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasInfinitesimalCharacterOnHarishChandraModule R
          (P.normalizedInduction δ (ν₀ + s • α)).toFrechet ξ ∧ ξ z = p.eval s

end Langlands.RealReductive
