import Langlands.Algebra.WittSemilinearGenerators

/-! # Fixed vectors from a periodic Witt submodule -/

set_option autoImplicit false
namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A finitely generated submodule periodic under an injective Frobenius-semilinear
map is contained in the span of fixed vectors. -/
def VirtualPeriodicSpanStatement {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    [PerfectRing k p] [IsAlgClosed k] {V : Type} [AddCommGroup V] [Module (WittVector p k) V]
    (D : V →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] V)
    (L : Submodule (WittVector p k) V) (r : ℕ) : Prop :=
  0 < r → Function.Injective D → L.FG → D^[r] '' (L : Set V) = L →
  L ≤ Submodule.span (WittVector p k) {x : V | D x = x}

end Langlands.Shimura.PEL.KottwitzPointCount
