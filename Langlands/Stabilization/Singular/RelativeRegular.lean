import Langlands.GroupScheme.Torus.Weights

/-! # Relative regularity on an identified torus -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory

set_option autoImplicit false

/-- Kottwitz's `(G,H)`-regularity on a common torus. For the geometric condition use
an algebraically closed field and the two embeddings obtained from an admissible match. -/
def IsRelativelyRegular {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (i : T.toGrp ⟶ G) (j : T.toGrp ⟶ H) (x : 𝟙_ _ ⟶ T.X) : Prop :=
  ∀ α ∈ roots i \ roots j, Lie.characterValue (A := k) α (toUnit _ ≫ x) ≠ 1

end Langlands.Stabilization.Singular
