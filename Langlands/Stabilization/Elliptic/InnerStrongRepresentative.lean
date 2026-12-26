import Langlands.Stabilization.Elliptic.RegularOrbitFiniteness
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Strongly regular elliptic rational classes of an inner form come from the quasi-split form -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Let `e` identify a quasi-split group `J`, whose derived groups are simply connected, with
`G` over the algebraic closure, inner to the Galois action. For every rational strongly regular
elliptic representative `r` of `G` there is a rational strongly regular elliptic representative
`y` of `J` whose image under `e` is conjugate to `r` over the algebraic closure. -/
def InnerStrongRepresentativeExistenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}
    (e : InnerIdentification J G), IsQuasiSplit J → IsConnectedReductive G →
    (∀ b : Choice F J, IsSimplyConnected b.derived) →
    ∀ r : StrongRepresentative F G, ∃ y : StrongRepresentative F J,
      IsConj (e.ψ.toFun (𝟙 _) (extendSection F J (AlgebraicClosure F) y.element))
        (extendSection F G (AlgebraicClosure F) r.element)

end Langlands.Stabilization.Elliptic
