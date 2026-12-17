import Langlands.GroupScheme.Loop.Lattices
import Langlands.AlgebraicGeometry.IndSchemePresentation

/-! # Ind-projectivity of the GL lattice functor -/

universe u

open CategoryTheory

namespace Langlands.GroupScheme.Loop

/-- Over every field the symmetric bounds are represented by projective schemes
with closed transitions and exhaust the lattice functor on every affine test. -/
def LatticeProjectiveStatement : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ),
    ∃ P : IndSchemePresentation (lattices (CommRingCat.of k) r), P.Projective ∧
      ∀ (n : ℕ) (A : CommAlgCat.{u} k), Set.range (P.points n A) =
        {L : Lattice r A | Lattice.Bounded n L}

end Langlands.GroupScheme.Loop
