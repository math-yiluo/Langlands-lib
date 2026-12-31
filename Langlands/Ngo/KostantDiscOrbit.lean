import Langlands.Ngo.OrdinaryResultant
import Langlands.Ngo.TwistedRegularOrbit

/-! # Integral conjugacy to the twisted section on a geometric disc -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open ToralTwist
universe u v w z

/-- At discriminant order at most one, the twisted Kostant section
represents every integral orbit with the given characteristic. -/
def KostantDiscOrbitStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}, GoodCharacteristic k p.base →
  ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {α : D →* P.Aut} {A : ToralTwist f ρ α}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((baseChange f).mapAut G).comp (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((baseChange f).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G} (K : KostantPair p e A B V W U χ ε)
    {L : Type u} [Field L] [Algebra k L] [IsAlgClosed L]
    {r : Spec (.of (PowerSeries L)) ⟶ S}, r ≫ f = Spec.algebraMap k (PowerSeries L) →
  ∀ a : Over.mk r ⟶ A.base.bundle, (A.discDiscriminant a).order ≤ 1 →
  ∀ x : Over.mk r ⟶ U.X, x ≫ K.pair.characteristic = a →
    ∃ g : Over.mk r ⟶ B.bundle.X, x = U.adjointAction.act g⁻¹ (a ≫ K.pair.sectionMap)

end Langlands.Ngo
