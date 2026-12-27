import Langlands.Endoscopy.Generic.SignedTrace
import Mathlib.FieldTheory.Separable

/-! # Finiteness of signed orbits in a separable characteristic polynomial fiber -/

namespace Langlands.Endoscopy.Generic
open MulAction
universe h

/-- A separable characteristic polynomial cuts out finitely many orbits
under the full signed fixed group in any equivariantly embedded skew space. -/
def SignedSeparableFiniteStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : Type h} [Group H] {T : Type} [MulAction H T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (ι : H →* GeneralLinear n E)
    (i : T → Matrix (Fin n) (Fin n) E),
    (∀ g, glTwist σ n hσ g = g → ∃ j, ι j = g) →
    Function.Injective i → (∀ v, signedAdjoint σ n (i v) = -i v) →
    (∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) →
    ∀ v : T, (i v).charpoly.Separable →
      (Set.range (fun y : {y : T // (i y).charpoly = (i v).charpoly} => orbit H y.val)).Finite

end Langlands.Endoscopy.Generic
