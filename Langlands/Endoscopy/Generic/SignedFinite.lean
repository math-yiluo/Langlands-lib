import Langlands.Endoscopy.Generic.SignedTrace

/-! # Finiteness of nilpotent orbits for the full signed fixed group -/

namespace Langlands.Endoscopy.Generic
open MulAction
universe h

/-- An equivariant injection into the signed skew matrices has only finitely
many orbits of nilpotents when the acting group maps onto the fixed group. -/
def SignedFiniteStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]
    [FiniteDimensional F E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {H : Type h} [Group H] {T : Type} [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T → Matrix (Fin n) (Fin n) E),
    (∀ g, glTwist σ n hσ g = g → ∃ j, ι j = g) →
    Function.Injective i → (∀ v, signedAdjoint σ n (i v) = -i v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    (Set.range (fun v : {v : T // IsNilpotent (i v)} => orbit H v.val)).Finite

end Langlands.Endoscopy.Generic
