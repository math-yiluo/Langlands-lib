import Langlands.Ngo.Local.CameralArc
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # Symmetric perfect pairings on the toral Lie representation -/

universe u v z
namespace Langlands.Ngo.Local

/-- When two and the Weyl group order are invertible, the additive
functionals on the character lattice admit a symmetric perfect pairing
invariant under all Weyl substitutions. -/
def DiscToralFormStatement : Prop :=
  ∀ (k : Type u) [Field k] [NeZero (2 : k)] {ι : Type v} {X : Type u} {Y : Type z}
    [AddCommGroup X] [AddCommGroup Y] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : RootDatum ι X Y) [Finite P.weylGroup],
    (Nat.card P.weylGroup : k) ≠ 0 →
    ∃ q : LinearMap.BilinForm k (X →+ k), q.IsSymm ∧ q.Nondegenerate ∧
      ∀ (w : P.weylGroup) (U V : X →+ k),
        q (U.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom)
          (V.comp w.val.weightEquiv.toLinearMap.toAddMonoidHom) = q U V

end Langlands.Ngo.Local
