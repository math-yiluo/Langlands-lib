import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.GaloisPointRational

/-! # Rational points of geometric twisted conjugacy classes

For a group scheme `G` over a field `F` with an automorphism `θ` and a rational point `p`,
the geometric twisted class of `p` consists of the rational points `y` whose image in
`G(F̄)` is twisted-conjugate to the image of `p`, i.e. `ȳ = g⁻¹ p̄ θ(g)` for some
`g ∈ G(F̄)`. Over a nonarchimedean local field of characteristic zero, two inputs control
the rational twisted class of `p`:

* closedness of the geometric class of a twisted semisimple point in `G(F)`
  (Mœglin–Waldspurger I.1.3 and I.4.11, via Zariski closedness of semisimple
  twisted classes, Springer–Steinberg II.3.6 and II.3.8);
* relative openness of the rational orbit in the rational points of the geometric orbit
  (Platonov–Rapinchuk–Rapinchuk, vol. I, Corollary 3.9).
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

/-- The rational points of the geometric twisted conjugacy class of `p`: the `y ∈ G(F)`
whose image in `G(F̄)` equals `g⁻¹ p θ(g)` for some `g ∈ G(F̄)`. -/
def geometricClass {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (θ : G ≅ G) (p : rationalPoints G) : Set (rationalPoints G) :=
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  let e := GaloisPointComparison.rationalExtend F (AlgebraicClosure F) G
  {y | ∃ g, e y = (rationalTwist (b.mapIso θ)).conj g (e p)}

/-- Over a nonarchimedean local field of characteristic zero, the rational points of the
geometric twisted class of a twisted semisimple point form a closed subset of `G(F)`. -/
def GeometricClassClosedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (θ : G ≅ G), FiniteGeometricOuterOrder θ →
    ∀ p : rationalPoints G, TwistedSemisimple θ p → IsClosed (geometricClass θ p)

/-- Over a nonarchimedean local field of characteristic zero, the rational twisted class
`{x⁻¹ p θ(x) | x ∈ G(F)}` is open in the rational points of the geometric twisted class:
it is cut out from them by an open subset of `G(F)`. -/
def RationalClassOpenStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (θ : G ≅ G) (p : rationalPoints G),
    ∃ U : Set (rationalPoints G), IsOpen U ∧
      U ∩ geometricClass θ p = Set.range fun x => (rationalTwist θ).conj x p

end Langlands.Endoscopy.SimultaneousTransfer
