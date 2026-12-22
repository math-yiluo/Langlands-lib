import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness

/-! # From local stable conjugacy at every place to the geometric adelic class -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- An adelic point that is geometrically conjugate at every place to the image of the
representative of a strongly regular elliptic stable class lies in the geometric adelic class
of that image. -/
def LocallyFromAdelicLocusStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (e : InnerIdentification J G),
    IsConnectedReductive J → IsConnectedReductive G →
    ∀ (z : StrongClass F J) (x : AdelicGroupPoints F G),
      e.LocallyFrom z x → x ∈ adelicLocus F G (e.image z)

end Langlands.Stabilization.Elliptic
