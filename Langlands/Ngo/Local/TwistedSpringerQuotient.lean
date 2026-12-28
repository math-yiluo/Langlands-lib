import Langlands.Ngo.Local.TwistedSpringerOrbit
import Langlands.Ngo.Local.SpringerFormQuotient

/-! # The reduced counting quotient of a twisted affine Springer fibre -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.GroupScheme.GaloisPoint Langlands.Ngo.ToralTwist
open Langlands.GroupTheory Langlands.Ngo.Counting
universe u v w z

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3200000 in
/-- A generically regular semisimple parameter for the twisted Kostant
pair over a finite field gives a Springer fibre with a proper reduced
quotient by a Frobenius-stable lattice. -/
def TwistedSpringerQuotientStatement : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (hg : GoodCharacteristic k p.base)
    {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {α : D →* P.Aut} {A : ToralTwist f ρ α}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : KostantPair p e A B V W U χ ε)
    {r : Spec (CommRingCat.of (PowerSeries k)) ⟶ S} (a : Over.mk r ⟶ A.base.bundle),
    r ≫ f = springerDiscStructure k k →
    (Spec.algebraMap (PowerSeries k) (LaurentSeries k) ≫ a.left) ⁻¹ᵁ A.regular = ⊤ →
    let q := SectionSymmetry.ofKostant K hg
    let Z := SpringerDatum.specialize (k := CommRingCat.of k) U.adjointAction r
      (a ≫ K.pair.sectionMap) K.regular
    IsClosedImmersionOnAffines Z.fibre.ι ∧
    ∃ (N : IndSchemePresentation Z.fibre.toFunctor)
      (M : IndSchemePresentation (q.picard (k := CommRingCat.of k) a ⋙ forget CommGrpCat))
      (T : N.Reduction) (R : M.Reduction) (_g : GrpObj R.X) (h : IsCommMonObj R.X),
      let J : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := Grp.mk R.X, comm := h }
      letI : LocallyOfFiniteType J.X.hom := R.finiteType
      ∃ α : SchemeAction J.toGrp T.X,
        N.Projective ∧ N.FiniteType ∧ M.FiniteType ∧ IsSeparated T.X.hom ∧
        (∀ (V : CommAlgCat.{u} k) [_root_.IsReduced V], Function.Bijective (T.points V)) ∧
        (∀ V : CommAlgCat.{u} k, ∃ e : affinePoints J.toGrp V →*
            (q.picard (k := CommRingCat.of k) a).obj V,
          (∀ j, e j = R.points V j) ∧ (_root_.IsReduced V → Function.Bijective e) ∧
          ∀ j x, T.points V (α.act j x) =
            ((q.action (k := CommRingCat.of k) a).action V).smul (e j) (T.points V x)) ∧
        Group.FG (componentGroup k J) ∧ HasQuasiCompactGeometricStabilizers k J α ∧
        HasFiniteTypeLatticeQuotients k J α ∧
        ∃ (L : DiscreteSubgroup k J) (Y : Over (Spec (CommRingCat.of k))) (π : T.X ⟶ Y),
          IsComponentLattice (componentProjection k J) (geometricFrobeniusOnPoints k J.toGrp)
            L.points ∧ IsReduced Y.left ∧ IsProper Y.hom ∧ IsOrbitQuotient L α π ∧
          Etale π.left ∧ Surjective π.left

end Langlands.Ngo.Local
