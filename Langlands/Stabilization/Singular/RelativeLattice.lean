import Langlands.Stabilization.Singular.InnerTransporter
import Langlands.Stabilization.Singular.RelativeCentre

/-! # The character lattice calculation for the projection of §6.5 -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Singular

open GroupScheme GroupScheme.AlgebraicFundamentalGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The preimage centralizer in the simply connected derived group has
fundamental group equal to the relative character module. -/
def RelativeLatticeStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : SemisimpleDatum F G) (hI : IsConnectedReductive r.I), IsSimplyConnected r.P →
    (∃! l : r.I ⟶ r.H, l ≫ r.j = r.i ≫ r.p) ∧
    ∀ l : r.I ⟶ r.H, l ≫ r.j = r.i ≫ r.p →
      IsClosedSubgroup l ∧
      Function.Injective (fundamentalGroupMap F (AlgebraicClosure F) r.I r.H hI r.hH l) ∧
      LinearMap.range (fundamentalGroupMap F (AlgebraicClosure F) r.I r.H hI r.hH l) =
        (relativeCharacters r.hH r.hJ r.j).toSubmodule

end Langlands.Stabilization.Singular
