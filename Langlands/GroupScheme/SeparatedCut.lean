import Langlands.AlgebraicGeometry.StableSeparatedOpen
import Langlands.GroupScheme.SchemeActionInvariantOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # An equivariant decomposition by a separated open over a field -/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry

namespace Langlands.GroupScheme.SchemeAction

universe u

/-- The canonical separated open is invariant. For a smooth acting group,
the action also restricts to its reduced closed complement. -/
def SeparatedCutStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (.of k))) (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (a : SchemeAction G X),
    let U := stableSeparatedOpen X.hom
    a.IsInvariantOpen U ∧
      (Smooth G.X.hom → ∀ (Z : Over (Spec (.of k))) (i : Z ⟶ X)
        [IsReduced Z.left] [IsClosedImmersion i.left],
        Set.range i.left = (U : Set X.left)ᶜ →
          ∃ b : SchemeAction G Z, ∀ (T : Over (Spec (.of k))) (g : T ⟶ G.X) (z : T ⟶ Z),
            b.act g z ≫ i = a.act g (z ≫ i))

end Langlands.GroupScheme.SchemeAction
