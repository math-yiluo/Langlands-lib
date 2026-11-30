import Langlands.AbelianScheme.CurveAlbanese

/-! # Existence of the Albanese pair of a smooth proper curve over a field -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Every smooth proper geometrically connected curve over a field has an Albanese pair: for
a field `k` and a curve `c : C ⟶ Spec k` with `IsSmoothProperCurve c`, there are an abelian
variety `J` over `k` and a `k`-morphism `F : C ×_k C ⟶ J` vanishing on the diagonal with the
universal property `IsAlbanese c J F`. For a curve of positive genus, `J` is the Jacobian of
`C` and `F` is the map `(P₁, P₂) ↦ [P₁] - [P₂]` (Milne, *Jacobian varieties*, Proposition
6.4 and Remark 6.5); for a curve of genus zero, `J` is zero. -/
def CurveAlbaneseExistenceStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k)),
    IsSmoothProperCurve c →
      ∃ (J : AbelianScheme (Spec (.of k))) (F : pullback c c ⟶ J.X.left), IsAlbanese c J F

end Langlands.AbelianScheme
