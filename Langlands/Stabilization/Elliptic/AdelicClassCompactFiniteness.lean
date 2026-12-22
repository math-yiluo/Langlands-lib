import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # Adelic conjugacy classes over one stable class meeting a compact set -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Above the image of one strongly regular elliptic stable class, only finitely many adelic
conjugacy classes meet a given compact subset of the adelic group. -/
def AdelicClassCompactFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    ∀ (z : StrongClass F J) (C : Set (AdelicGroupPoints F G)), IsCompact C →
      {a : AdelicClasses F G (e.image z) | ∃ x ∈ C, ConjClasses.mk x = a.val}.Finite

end Langlands.Stabilization.Elliptic
