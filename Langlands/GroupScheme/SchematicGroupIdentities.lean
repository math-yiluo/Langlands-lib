import Langlands.GroupScheme.SchematicHomEquality

/-! # Group identities after schematically dominant base change -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme

/-- Test commutativity of a flat separated group scheme, and the group
homomorphism identities from a flat group into a separated one, after a
quasi-compact schematically dominant base change. -/
def SchematicGroupIdentitiesStatement : Prop :=
  ∀ {S T : Scheme.{u}} (b : T ⟶ S) [IsSchemeTheoreticallyDominant b] [QuasiCompact b]
    (H : GroupScheme S) [Flat H.X.hom],
    (∀ [IsSeparated H.X.hom], IsCommMonObj ((baseChange b).obj H).X → IsCommMonObj H.X) ∧
    ∀ (G : GroupScheme S) [IsSeparated G.X.hom] (f : H.X ⟶ G.X),
      IsMonHom ((Over.pullback b).map f) → IsMonHom f

end Langlands.GroupScheme
