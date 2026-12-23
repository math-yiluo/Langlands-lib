import Langlands.Ngo.Hitchin.FixedTorusSections
import Mathlib.RepresentationTheory.Coinvariants

/-! # The fixed torus of a lattice with finite coinvariants -/

noncomputable section

universe u v w d
open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

/-- Finite cocharacter coinvariants force the scheme of fixed points to be
killed by the group order. If the order is invertible, this scheme is finite
and formally unramified over the field. -/
def FixedTorusCoinvariantsStatement : Prop :=
  ∀ (k : Type u) [Field k] {I : Type v} [Fintype I] {N : Type w} [AddCommGroup N]
    (b : Module.Basis I ℤ N) {G : Type d} [Group G] [Fintype G] (ρ : Representation ℤ G N),
    Finite ρ.Coinvariants →
    Fintype.card G • 𝟙 (fixedTorus k b ρ) = 0 ∧
      (IsUnit (Fintype.card G : k) →
        IsFinite (fixedTorus k b ρ).X.hom ∧ FormallyUnramified (fixedTorus k b ρ).X.hom)

end Langlands.Ngo.Hitchin
