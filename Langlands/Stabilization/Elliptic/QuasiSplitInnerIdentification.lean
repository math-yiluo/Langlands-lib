import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # A quasi-split inner form with an inner identification over the algebraic closure -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Every connected reductive group over a field is an inner form of a quasi-split group:
some quasi-split group `J` over the same field admits an inner identification with it over
the algebraic closure. -/
def QuasiSplitInnerIdentificationStatement : Prop :=
  ∀ {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G →
    ∃ J : GroupScheme (Spec (CommRingCat.of F)),
      IsQuasiSplit J ∧ Nonempty (InnerIdentification J G)

end Langlands.Stabilization.Elliptic
