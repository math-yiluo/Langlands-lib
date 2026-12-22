import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # Strongly regular elliptic stable classes meeting a compact adelic set -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Only finitely many strongly regular elliptic stable classes of the reference group have
an image whose geometric adelic class meets a given compact subset of the adelic group. -/
def StrongClassCompactFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    ∀ C : Set (AdelicGroupPoints F G), IsCompact C →
      {z : StrongClass F J | ∃ x ∈ C, x ∈ adelicLocus F G (e.image z)}.Finite

end Langlands.Stabilization.Elliptic
