import Langlands.AbelianScheme.LieDeterminant
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification

/-! # Frobenius valuations from ranks of Lie projectors over finite fields -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain

namespace Langlands.AbelianScheme

/-- The order of Frobenius at a prime above the characteristic, measured by
the rank of the corresponding idempotent on the actual Lie algebra. -/
def FieldFrobeniusLieRankStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] [CharP k p] (g : ℕ)
    (A : AbelianScheme (Spec (.of k))) (α : 𝓞 L →+* End A),
    2 * g = Module.finrank ℚ L → A.HasRelativeDimension g →
    ∀ π : 𝓞 L, α π = fieldFrobenius A →
    ∀ w : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ w.asIdeal →
    ∀ x : 𝓞 L, (p : 𝓞 L) ∣ x ^ 2 - x →
      (∀ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal →
        (x - 1 ∈ v.asIdeal ↔ v = w)) →
      (w.valuation L (π : L)) ^ (w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ) =
        (w.valuation L (Nat.card k : L)) ^
          Module.finrank Γ(Spec (.of k), ⊤)
            (LinearMap.range (lieSectionOrderAction A α (Over.mk (𝟙 ⊤)) x))

end Langlands.AbelianScheme
