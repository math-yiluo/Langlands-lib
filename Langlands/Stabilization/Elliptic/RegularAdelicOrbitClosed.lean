import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # Closed adelic conjugacy classes in the strongly regular elliptic locus -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Every adelic point in the geometric adelic class of the image of a strongly regular
elliptic stable class has a closed conjugacy class in the adelic group. -/
def RegularAdelicOrbitClosedStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    ∀ (z : StrongClass F J) (y : AdelicGroupPoints F G), y ∈ adelicLocus F G (e.image z) →
      IsClosed {x : AdelicGroupPoints F G | IsConj y x}

end Langlands.Stabilization.Elliptic
