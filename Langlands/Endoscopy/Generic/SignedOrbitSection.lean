import Langlands.Endoscopy.Generic.SignedTrace
import Langlands.Endoscopy.Generic.SignedShift
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A local section through the opposite shift in the fixed Lie algebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Filter MulAction
open scoped _root_.Topology
universe h

/-- For the fixed group of the signed twist, the orbit of the opposite shift
admits a local section on the nilpotent cone. No other nilpotent orbit has
the shift in its closure. -/
def SignedOrbitSectionStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [CharZero F] [CompleteSpace F]
    {E : Type} [NontriviallyNormedField E] [CharZero E] [CompleteSpace E]
    [NormedAlgebra F E] [FiniteDimensional F E]
    {T : Type} [TopologicalSpace T]
    {H : Type h} [Group H] [TopologicalSpace H] [T2Space H] [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (ι : H →* GeneralLinear (n+1) E) (i : T → Matrix (Fin (n+1)) (Fin (n+1)) E) (z : T),
    Topology.IsEmbedding ι → (∀ g, glTwist σ (n+1) hσ g = g ↔ ∃ j, ι j = g) →
    Continuous i → Function.Injective i → (∀ v, signedAdjoint σ (n+1) (i v) = -i v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) → i z = oppositeUnitShift (n+1) E →
    IsNilpotent (i z) ∧ (i z) ^ n ≠ 0 ∧
    (∃ a : T → H, a z = 1 ∧ ContinuousAt a z ∧
      (∀ᶠ v in 𝓝 z, IsNilpotent (i v) → a v • z = v) ∧
      ∀ᶠ v in 𝓝 z, v ∈ orbit H z → a v • z = v) ∧
    ∀ v, IsNilpotent (i v) → v ∉ orbit H z → z ∉ closure (orbit H v)

end Langlands.Endoscopy.Generic
