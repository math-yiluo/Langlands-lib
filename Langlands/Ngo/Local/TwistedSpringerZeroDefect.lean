import Langlands.Ngo.Local.TwistedSpringerOrbit
import Langlands.Ngo.Local.SpringerDimension
import Langlands.Ngo.Local.DiscFrame

/-! # Zero-dimensional affine Springer fibres on a twisted geometric disc -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

set_option maxHeartbeats 3600000 in
/-- Ngô, Corollary 3.7.2 on a geometric disc for a twisted Kostant pair.
Vanishing of the dimension can be tested on the local Picard functor
or on the Lie defect in split coordinates. -/
def TwistedSpringerZeroDefectStatement : Prop :=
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
    {L : Type u} [Field L] [Algebra k L] [Algebra.IsAlgebraic k L] [IsAlgClosed L]
    {r : Spec (CommRingCat.of (PowerSeries L)) ⟶ S} (a : Over.mk r ⟶ A.base.bundle),
    r ≫ f = springerDiscStructure k L →
    (Spec.algebraMap (PowerSeries L) (LaurentSeries L) ≫ a.left) ⁻¹ᵁ A.regular = ⊤ →
    let q := SectionSymmetry.ofKostant K hg
    let Z := SpringerDatum.specialize (k := CommRingCat.of L) U.adjointAction r
      (a ≫ K.pair.sectionMap) K.regular
    let J := q.picard (k := CommRingCat.of L) a ⋙ forget CommGrpCat
    ∃ (d : DiscParameter L p) (hf : Module.Finite (PowerSeries L) (cameralAlgebra (discArc p d))),
      letI := hf
      d.left = ((A.splitBaseFrame p e (ρ.discFrame r)).symm a).left ∧ GenericRegular p d ∧
      (∃ M : IndSchemePresentation Z.fibre.toFunctor, M.Projective ∧ M.FiniteType) ∧
      (∃ N : IndSchemePresentation J, N.FiniteType) ∧
      ∀ M : IndSchemePresentation Z.fibre.toFunctor,
        (M.dim = 0 ↔ lieDefectDimension (discArc p d) = 0) ∧
        (∀ N : IndSchemePresentation J, M.dim = 0 ↔ N.dim = 0) ∧
        (M.dim = 0 →
          (∀ T, Function.Bijective (Z.regularInclusion.app T)) ∧
          complementDimension (K := L) Z.regularInclusion = ⊥ ∧
          ∃ e : J ≅ Z.fibre.toFunctor,
            ∀ (T : CommAlgCat.{u} L) (j j' : (q.picard (k := CommRingCat.of L) a).obj T),
              e.hom.app T (j * j') = ((q.action (k := CommRingCat.of L) a).action T).smul j (e.hom.app T j'))

end Langlands.Ngo.Local
