import Langlands.Global.AdelicOpenImage
import Langlands.GroupScheme.Derived.CocenterQuotientStatement
import Langlands.GroupScheme.SimplyConnected.Basic

/-! # Surjectivity onto the cocenter at the finite places -/

namespace Langlands.Global

open _root_.AlgebraicGeometry GroupScheme

set_option autoImplicit false

/-- Let `G` be a connected reductive group over a number field `F` whose derived subgroup `D` is
simply connected, and let `q : G → C` be the quotient by `D`, an fppf quotient onto a torus.
At every finite place `v`, the map `G(F_v) → C(F_v)` is surjective (Kneser's vanishing of
`H¹(F_v, D)`). -/
def FiniteCocenterSurjectivityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G D : GroupScheme (Spec (CommRingCat.of F)))
    (d : D ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d → IsSimplyConnected D →
    ∀ (C : GroupScheme (Spec (CommRingCat.of F))) (q : G ⟶ C), IsTorus C →
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
      ∀ v : FinitePlace F,
        Function.Surjective (G.affinePointsTarget q (placeCompletion F (.inr v)))

end Langlands.Global
