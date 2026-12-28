import Langlands.Ngo.Local.TwistedSpringerOrbit
import Langlands.Ngo.Local.SpringerDimension
import Langlands.Ngo.Local.DiscFrame

/-! # Dimensions on a twisted geometric disc -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

set_option maxHeartbeats 2600000 in
/-- Dimensions of the twisted local Picard functor and the two Springer
loci in split coordinates. The split strict inequality implies the
corresponding strict inequality and zero-dimensional criterion here. -/
def TwistedSpringerDimensionStatement : Prop :=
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
      let δ := lieDefectDimension (discArc p d)
      let m := (↑(↑δ : ℕ∞) : WithBot ℕ∞)
      let n := complementDimension (K := L) Z.regularInclusion
      d.left = ((A.splitBaseFrame p e (ρ.discFrame r)).symm a).left ∧ GenericRegular p d ∧
      (∃ M : IndSchemePresentation Z.fibre.toFunctor, M.Projective) ∧
      (∃ M : IndSchemePresentation J, M.FiniteType) ∧
      (∃ M : IndSchemePresentation Z.regularPart.toFunctor, M.FiniteType) ∧
      (∀ M : IndSchemePresentation J, M.dim = m) ∧
      (∀ M : IndSchemePresentation Z.regularPart.toFunctor, M.dim = m) ∧
      (∃ x, IsCameralLift (discArc p d) x) ∧
      (∀ x, IsCameralLift (discArc p d) x →
        ∃ hx : HasFreeOrbit (LaurentSeries L) (toralAction L p.rootDatum) x,
          2 * δ + cameralConductor p.rootDatum x hx = discriminantOrder (discArc p d)) ∧
      ∀ M : IndSchemePresentation Z.fibre.toFunctor,
        M.dim = max m n ∧ (NonregularDimensionDropStatement.{u} →
          n < M.dim ∧ M.dim = m ∧ (M.dim = 0 → ∀ T, Function.Bijective (Z.regularInclusion.app T)))

end Langlands.Ngo.Local
