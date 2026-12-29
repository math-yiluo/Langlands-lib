import Langlands.Ngo.Hitchin.BunStack
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Spreading a family of torsors to finite type parameters -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- A bundle with affine parameters on a separated finite type scheme over a
field is induced by a family with locally finite type parameters. -/
def BunSpreadingStatement : Prop :=
  ∀ {k : Type u} [Field k] (X : Over (Spec (.of k)))
    [IsSeparated X.hom] [QuasiCompact X.hom] [LocallyOfFiniteType X.hom]
    (G : GroupScheme X.left) [IsAffineHom G.X.hom] [Smooth G.X.hom]
    (W : Over (Spec (.of k))) [IsAffine W.left] (P : Bun X G W),
    ∃ (V : Over (Spec (.of k))) (f : W ⟶ V) (R : Bun X G V),
      LocallyOfFiniteType V.hom ∧ Nonempty (P ≅ (Bun.restrict X G f).obj R)

end Langlands.Ngo.Hitchin
