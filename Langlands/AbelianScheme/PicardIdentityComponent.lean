import Langlands.AbelianScheme.GroupScheme
import Langlands.GroupScheme.RelativeIdentityComponent
import WeilConjectures.AlgebraicGeometry.Picard.Group

/-! # The identity component of the Picard scheme of a scheme over a field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- A commutative group scheme `P` over a field `k` is the identity component `Pic⁰_{X/k}` of
the Picard scheme of `p : X ⟶ Spec k`: there are a commutative group scheme `Q` over `k`
representing the relative Picard functor `Pic_{X/k}` (`AlgebraicGeometry.picardFunctor p`,
the fppf sheafification of `T ↦ Pic (X ×_k T)`), by a representation `e` that turns the
tensor product of line bundles into the group law of `Q` (`AlgebraicGeometry.IsPicardMul`),
and a homomorphism `P ⟶ Q` which is an open immersion onto the identity component of `Q`
(`Langlands.GroupScheme.IsRelativeIdentityComponent`). This is the identity component
`Pic⁰_{X/k}` of Bosch, Lütkebohmert and Raynaud, *Néron models*, §8.4, and §9.2,
Example 8 for curves. The predicate asserts the existence of `Q`, so it holds only when the
Picard functor of `p` is representable by a scheme. -/
def IsPicardIdentityComponent {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (P : CommGroupScheme (Spec (.of k))) : Prop :=
  ∃ (Q : CommGroupScheme (Spec (.of k))) (e : (picardFunctor p).obj.RepresentableBy Q.X)
    (i : P ⟶ Q), IsPicardMul p e ∧
      Langlands.GroupScheme.IsRelativeIdentityComponent Q.toGrp (CommGroupScheme.groupHom i)

end Langlands.AbelianScheme
