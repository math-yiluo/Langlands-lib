import Langlands.Algebra.CentralSimple.UnitaryTraceForm

/-! # The trace embedding for the standard maximal-Witt adjoint -/

open Module
open Langlands.GroupScheme.Quaternionic Langlands.Shimura.FiniteUnitary

namespace Langlands.CentralSimple

universe u

/-- A field with involution embeds by its regular representation, in a suitable basis,
into matrices with the standard antidiagonal unitary adjoint. -/
def UnitaryTraceWittEmbedding : Prop :=
  ∀ (F E P : Type u) [Field F] [CharZero F] [Field E] [Field P]
    [Algebra F E] [Algebra E P] [Algebra F P] [IsScalarTower F E P]
    [FiniteDimensional F E] [FiniteDimensional E P]
    (c : E ≃ₐ[F] E) (hc : Function.Involutive c) (σ : FirstKindInvolution F P),
    c ≠ 1 → (∀ e : E, σ (algebraMap E P e) = algebraMap E P (c e)) →
    ∃ ρ : P →ₐ[E] Matrix (Fin (finrank E P)) (Fin (finrank E P)) E,
      Function.Injective ρ ∧
      ∀ x, ρ (σ x) = maxWittAdjoint (UnitaryTraceForm.involutionOfAlgEquiv c hc)
        (finrank E P) (ρ x)

end Langlands.CentralSimple
