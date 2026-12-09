import Langlands.Representation.Archimedean.HermitianGrading

/-!
# The `𝔨`-part of a central element of `U(𝔤)`

For a pair `(𝔤, K)` with a Hermitian grading (`HermitianGrading`), this file states
`HermitianCentreDecompositionStatement`: every `Ad(K)`-fixed central element `z ∈ U(𝔤)` has a
`𝔨`-part `u ∈ U(𝔨)` (`IsCentreKPart`), and `Ω_𝔨 − Z` is a `𝔨`-part of the Casimir element.

This file states the result and does not prove it. See `HermitianCentreDecompositionStatement.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uι

/-- **The `𝔨`-part of a central element.** For `𝔤` finite-dimensional: every element `z` of
the centre of `U(𝔤)` fixed by the action of `K` on `U(𝔤)` has a `𝔨`-part, an element `u ∈ U(𝔨)`
commuting with `U(𝔨)`, fixed by `K`, with `z − u ∈ U(𝔤) 𝔭⁻` (`IsCentreKPart`); and for symmetric,
`𝔤`-invariant and `K`-invariant Casimir data, `Ω_𝔨 − Z` (`casimirKPart`) is a `𝔨`-part of the
Casimir element `Ω = Σᵢ aᵢ bᵢ` (`casimirElement`). -/
def HermitianCentreDecompositionStatement : Prop :=
  ∀ {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {P : HarishChandraPair K L} (G : HermitianGrading P),
    (∀ z : UniversalEnvelopingAlgebra ℂ L,
      z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →
      (∀ k : K, P.envelopingAd k z = z) →
      ∃ u : UniversalEnvelopingAlgebra ℂ P.kAlgebra, G.IsCentreKPart z u) ∧
    ∀ {ι : Type uι} [Fintype ι] {a b : ι → L},
      (∑ i, a i ⊗ₜ[ℂ] b i = ∑ i, b i ⊗ₜ[ℂ] a i) →
      (∀ x : L, ∑ i, (⁅x, a i⁆ ⊗ₜ[ℂ] b i + a i ⊗ₜ[ℂ] ⁅x, b i⁆) = 0) →
      (∀ k : K, ∑ i, P.ad k (a i) ⊗ₜ[ℂ] P.ad k (b i) = ∑ i, a i ⊗ₜ[ℂ] b i) →
      G.IsCentreKPart (casimirElement a b) (G.casimirKPart a b)

end Langlands.Archimedean
