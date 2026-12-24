import Langlands.Stabilization.Geometric.OrbitalClasses

/-! # Detecting unipotence after extending the ground field -/

open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- One closed linear embedding detects unipotence. Localization preserves
and reflects this condition, even for representations defined only over
the extension field. -/
def UnipotentScalarExtensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (C : Component F) (x : C.points),
    (∀ (n : ℕ) (ρ : MatrixRepresentation C.G (Fin n)), IsClosedSubgroup ρ →
      (C.Unipotent x ↔ IsNilpotent ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) F) - 1))) ∧
    ∀ {K : Type u} [Field K] [CharZero K] [Algebra F K]
      {D : Component K} (l : ComponentLocalization C D),
      D.Unipotent (l.onPoints x) ↔ C.Unipotent x

end Langlands.Stabilization.Geometric
