import Langlands.Endoscopy.Generic.SignedGermOrbits

/-! # Nilpotence index of the regular signed representatives -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory Tempered MulAction
universe g o k

/-- Vanishing of the penultimate power forces strict rank loss. In particular
all regular terms of a signed germ have maximal nilpotence index. -/
def SignedLowerRankStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    {T : Type} [AddCommGroup T] [Module F T]
    (σ : E ≃ₐ[F] E) (_hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    i z = oppositeUnitShift (n+1) E →
    (∀ y, i y ^ n = 0 → signedOrbitDimension i y < signedOrbitDimension i z) ∧
    ∀ [TopologicalSpace T] {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G] [MulAction G T] (μ : Measure G)
      {O : Type o} (D : CharacterGerm.{0,0,o,k} Unit T O) (r₀ : O),
      SignedGermData μ i z D r₀ →
      ∃ x : O → T, x r₀ = z ∧ (∀ r p, x r ∈ orbit G (x p) → r = p) ∧
        ∀ r, QuotientOrbital μ (x r) (D.regular r) ∧
          (∀ m : ℕ, i (x r) ^ m = 0 ↔ n+1 ≤ m)

end Langlands.Endoscopy.Generic
