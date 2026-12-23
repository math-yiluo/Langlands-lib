import Langlands.Endoscopy.Generic.SignedTrace
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A contracting lattice for the signed fixed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter
open scoped _root_.Topology
universe h

/-- The entrywise unit lattice admits contraction with inverse shifts
lifted by commutators for every nilpotent in the lattice. -/
def SignedNilContractionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [ProperSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CharZero E] [IsUltrametricDist E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    {H : Type h} [Group H] [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T →ₗ[F] Matrix (Fin n) (Fin n) E),
    (∀ g, glTwist σ n hσ g = g → ∃ j, ι j = g) →
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ n v = -v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    ∃ L : AddSubgroup T, (∀ v, v ∈ L ↔ ∀ a b, ‖i v a b‖ ≤ 1) ∧
      IsOpen (L : Set T) ∧ IsCompact (L : Set T) ∧
      ∀ p : Fˣ, Tendsto (fun a : ℕ => (p : F) ^ a) atTop (𝓝 0) →
        ∀ x ∈ L, IsNilpotent (i x) →
          ∃ g : H, p⁻¹ • g • x ∈ L ∧ ∀ s ∈ L, ∃ u y : T,
            u - g⁻¹ • s ∈ L ∧ i u = i y * i x - i x * i y

end Langlands.Endoscopy.Generic
