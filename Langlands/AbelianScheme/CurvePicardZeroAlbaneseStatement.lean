import Langlands.AbelianScheme.CurveAlbanese
import Langlands.AbelianScheme.PicardIdentityComponent

/-! # The Albanese variety of a smooth proper curve is the identity component of its Picard
scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The Albanese variety of a smooth proper geometrically connected curve over a field is
isomorphic, as a commutative group scheme, to the identity component of its Picard scheme
(J. S. Milne, *Jacobian varieties*, Proposition 6.4 and Remark 6.5, where the Jacobian
`Pic⁰_{C/k}` with the map `(P₁, P₂) ↦ [P₁] - [P₂]` is shown to have the Albanese property).
For a field `k`, a curve `c : C ⟶ Spec k` with `IsSmoothProperCurve c`, an abelian variety
`J` over `k` with `F : C ×_k C ⟶ J` such that `IsAlbanese c J F`, and a commutative group
scheme `P` over `k` with `IsPicardIdentityComponent c P`, the commutative group schemes
underlying `J` and `P` are isomorphic. -/
def CurvePicardZeroAlbaneseStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left)
    (P : CommGroupScheme (Spec (.of k))),
    IsSmoothProperCurve c → IsAlbanese c J F → IsPicardIdentityComponent c P →
      Nonempty (J.toCommGroupScheme ≅ P)

end Langlands.AbelianScheme
