import Langlands.Stabilization.Coefficient.Centre
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Finiteness of the global localization kernel for a dual centre -/

namespace Langlands.Stabilization.Coefficient

/-- Finiteness for all finitely generated character modules, with vanishing for cyclic action. -/
def KerOneStatement : Prop :=
  ∀ {F M : Type} [Field F] [NumberField F] [AddCommGroup M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Gal(AlgebraicClosure F/F) M)
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F))),
    Finite (kerOne ρ hρ) ∧
      (IsCyclic (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) → Subsingleton (kerOne ρ hρ))

end Langlands.Stabilization.Coefficient
