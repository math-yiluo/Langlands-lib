import Langlands.Global.AdelicOpenImage
import Langlands.GroupScheme.Derived.CocenterQuotientStatement
import Langlands.GroupScheme.SimplyConnected.Basic

/-! # Adelic points of the cocenter as rational points times images -/

namespace Langlands.Global

open _root_.AlgebraicGeometry GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- Let `G` be a connected reductive group over a number field `F` whose derived subgroup `D` is
simply connected, and let `q : G → C` be the quotient by `D`, an fppf quotient onto a torus.
Every adelic point of `C` is a rational point of `C` times the image of an adelic point of `G`:
`C(𝔸_F) = C(F) · q(G(𝔸_F))`. -/
def AdelicCocenterFactorizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G D : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] (d : D ⟶ G), IsConnectedReductive G → IsDerivedSubgroup d →
    IsSimplyConnected D → ∀ (C : GroupScheme (Spec (CommRingCat.of F))) [IsAffine C.X.left]
      (q : G ⟶ C), IsTorus C → RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q →
      ∀ y : AdelicGroupPoints F C, ∃ b : AdelicGroupPoints F G,
        y * (AdelicGroupPoints.map F G C q b)⁻¹ ∈ AdelicGroupPoints.rationalSubgroup F C

end Langlands.Global
