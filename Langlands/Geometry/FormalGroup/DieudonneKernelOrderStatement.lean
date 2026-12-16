import Langlands.Geometry.FormalGroup.DieudonneTowerHom
import Langlands.GroupScheme.Torus.KernelCocharacters
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # Finite kernel order from a tower pullback -/

open AlgebraicGeometry CategoryTheory

namespace Langlands.FiniteDieudonneRealization

universe u

/-- Once the level kills the integral cokernel, the group scheme kernel
at this level has order given by its Witt length. -/
def KernelOrderStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
    (D : FiniteDieudonneRealization p k) {G H : PDivisibleGroup (CommRingCat.of k) p}
    (f : G ⟶ H) (n : ℕ),
    (∀ x : (D.system G).limit.X,
      (p : WittVector p k) ^ n • x ∈ LinearMap.range (D.pull f).val) →
    ∀ x : Spec (CommRingCat.of k),
      (CommGroupScheme.kernel (f.app n)).X.hom.finrank x =
        p ^ (Module.length (WittVector p k)
          ((D.system G).limit.X ⧸ LinearMap.range (D.pull f).val)).toNat

end Langlands.FiniteDieudonneRealization
