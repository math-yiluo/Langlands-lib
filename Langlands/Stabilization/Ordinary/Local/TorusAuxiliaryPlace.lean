import Langlands.Stabilization.Ordinary.Local.FullPlaceInsertion
import Langlands.Stabilization.Ordinary.Local.TorusNormVanishing

/-! # Moving an invariant tensor to an auxiliary full place -/

open CategoryTheory Langlands.Tate
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open scoped MonoidalCategory

namespace Langlands.Stabilization.Ordinary.Local

open TorusNorm

universe u

/-- A full place can absorb the obstruction to approximating an insertion
at any other full place, even with a different multiplicative module. -/
def TorusAuxiliaryPlaceStatement : Prop :=
  ∀ (F E : Type u) [Field F] [Field E] [NumberField F] [NumberField E]
    [Algebra F E] [IsGalois F E] [Fintype (E ≃ₐ[F] E)]
    (M N D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) [Module.Free IntegralScalar.{u} D]
    (P : FullPlace M) (Q : FullPlace N) (x : (M ⊗ D).ρ.invariants),
    ∃ (y : (N ⊗ D).ρ.invariants) (z : (unitsRepresentation F E ⊗ D).ρ.invariants)
      (b : (adelic D).V),
      insertTensor D P.inclusion x - insertTensor D Q.inclusion y =
        principal D z + normToInvariants (adelic D) b

end Langlands.Stabilization.Ordinary.Local
