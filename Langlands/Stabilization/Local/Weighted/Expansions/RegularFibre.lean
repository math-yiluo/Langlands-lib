import Langlands.Stabilization.Local.Weighted.Expansions.StableFibre
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows

/-! # Regularity and centralizer components on an inner fibre -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Endoscopy.SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj

universe u

set_option maxHeartbeats 2000000 in
/-- In an inner chart the image of a strongly regular point is strongly
regular. For every regular model of a geometrically inner twist, the
full rational stabilizer is the neutral one and the index is one. -/
def RegularFibreStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (θ : G ≅ G), IsConnectedReductive G → GeometricallyInner θ →
    ∀ x : Regular θ,
      (∀ m : RegularModel θ x.val,
        neutralPoints m.i = (rationalTwist θ).centralizer x.val ∧
        componentIndex (neutralPoints m.i) ((rationalTwist θ).centralizer x.val) = 1) ∧
      ∀ {H D : GroupScheme (Spec (CommRingCat.of k))}
        (i : G ⟶ H) (q : H ⟶ D) (j : G.X ⟶ H.X),
        IsConnectedReductive H → IsTorus D → IsClosedSubgroup i →
        RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q →
        (∀ (U : Over (Spec (CommRingCat.of k))) (g t y : U ⟶ G.X),
          (g * t * (y ≫ θ.hom.hom.hom)) ≫ j =
            (g ≫ i.hom.hom) * (t ≫ j) * (y ≫ i.hom.hom)) →
        Nonempty (RegularModel (Iso.refl H) (x.val ≫ j))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RegularFibreStatement
