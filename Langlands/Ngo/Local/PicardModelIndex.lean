import Langlands.Ngo.Local.PicardSequence
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponents

/-! # Component index in a finite-field model of the local Picard group -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Ngo.Local

set_option maxHeartbeats 1600000 in
/-- A comparison natural on reduced tests and surjective on geometric
points sends the component lift onto a finite-index group of components. -/
def PicardModelIndexStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    let K := AlgebraicClosure k
    ∀ a : DiscParameter K p, GenericRegular p a →
    let A := CommAlgCat.of K K
    ∀ (J : CommGroupScheme (Spec (CommRingCat.of k))) [LocallyOfFiniteType J.X.hom],
      let B := baseChanged k K J.toGrp
      let β := (rationalCoeffEquiv K B).symm.trans (baseChangeCoeffEquiv k K J.toGrp)
      ∀ ρ : ∀ (T : CommAlgCat.{u} K) [_root_.IsReduced T],
          (c.picard a).obj T →* B.affinePoints T,
        Function.Surjective (ρ A) →
        (∀ (T V : CommAlgCat.{u} K) [_root_.IsReduced T] [_root_.IsReduced V]
          (f : T ⟶ V) x, ρ V ((c.picard a).map f x) = B.affinePointMap f (ρ T x)) →
        ∀ (P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat))
          (Λ : Type u) [CommGroup Λ] (l : Λ →* (c.picard a).obj A),
          c.IsComponentLift a l P →
          let r := β.toMonoidHom.comp ((ρ A).comp l)
          (r.range.map (componentProjection k J)).FiniteIndex

end Langlands.Ngo.Local
