import Langlands.GroupScheme.Loop.Lattice
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The punctured frame and change of lattice coefficients -/

universe u

open scoped TensorProduct

namespace Langlands.GroupScheme.Loop

/-- Coefficient extension agrees with scalar extension along the map on discs,
preserves every bound and satisfies the two functor laws. -/
def LatticeBaseChangeStatement : Prop :=
  ∀ {r : ℕ} {A : Type u} [CommRing A] (L : Lattice r A),
    Lattice.extend (RingHom.id A) L.val = L.val ∧
    ∀ {B : Type u} [CommRing B] (f : A →+* B),
      IsLattice (Lattice.extend f L.val) ∧
      (∀ {N}, Lattice.Bounded N L → Lattice.HasBounds N (Lattice.extend f L.val)) ∧
      (∀ {C : Type u} [CommRing C] (g : B →+* C),
        Lattice.extend g (Lattice.extend f L.val) = Lattice.extend (g.comp f) L.val) ∧
      (letI : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
       ∃ e : PowerSeries B ⊗[PowerSeries A] L.val ≃ₗ[PowerSeries B] Lattice.extend f L.val,
         ∀ x : L.val, (e (1 ⊗ₜ[PowerSeries A] x)).val = Lattice.mapColumns f x.val)

end Langlands.GroupScheme.Loop
