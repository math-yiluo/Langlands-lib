import Langlands.Stabilization.Elliptic.FirstObstruction
import Langlands.Stabilization.Elliptic.TorusVariation

/-! # Variation of the first obstruction within an adelic conjugacy class -/

namespace Langlands.Stabilization.Elliptic

open _root_.AlgebraicGeometry GroupScheme Global

open scoped CategoryTheory.MonObj

set_option autoImplicit false

/-- The first classes of the conjugates form the translate of the torus variations. -/
def OrbitVariationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (r : RegularDatum F G), r.IsRegularElliptic → ∀ γA : AdelicGroupPoints F G,
    fromAdeles F G (ConjClasses.mk γA) = fromClosure F G r.geometricClass →
    ∀ y, r.HasFirstClass γA y → ∀ y',
      (∃ k : AdelicGroupPoints F G, r.HasFirstClass (k * γA * k⁻¹) y') ↔
        IsTorusVariation r.a (y' / y)

end Langlands.Stabilization.Elliptic
