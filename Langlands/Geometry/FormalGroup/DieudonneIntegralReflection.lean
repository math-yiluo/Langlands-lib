import Langlands.Geometry.FormalGroup.DieudonneRationalRealization

/-! # Detecting integral tower morphisms on Dieudonné modules -/

universe u

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.DieudonneRealization

/-- A rational morphism of towers comes from a tower morphism if its contravariant
realization carries the integral module of the target into that of the source. -/
def IntegralReflectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (D : DieudonneRealization p k) {G H : PDivisibleGroup (CommRingCat.of k) p}
    (f : PDivisibleGroup.RationalHom G H),
    (∀ x : (D.obj H).X, ∃ y : (D.obj G).X,
      D.rationalMap f ((1 : FractionRing (WittVector p k)) ⊗ₜ[WittVector p k] x) =
        1 ⊗ₜ[WittVector p k] y) →
    ∃ h : G ⟶ H, f = PDivisibleGroup.RationalHom.ofHom h

end Langlands.DieudonneRealization
