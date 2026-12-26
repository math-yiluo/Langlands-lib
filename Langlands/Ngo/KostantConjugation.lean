import Langlands.Ngo.CameralTwistedComparison

/-! # Integral conjugation by the twisted Kostant centralizer -/

noncomputable section
set_option maxHeartbeats 700000
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

/-- If an inverse translate of the Kostant point extends, the same conjugation
of each section of its centralizer extends, even at singular specializations. -/
def KostantConjugationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}, GoodCharacteristic k p.base →
  ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair p e A B V W U χ ε),
    IsAffineHom K.centralizer.X.hom ∧ Smooth K.centralizer.X.hom ∧
    ∀ {R T : Over S} (u : T ⟶ R) [IsSchemeTheoreticallyDominant u.left]
      (a : R ⟶ A.base.bundle) (j : Over.mk a.left ⟶ K.centralizer.X)
      (g : T ⟶ B.bundle.X) (x : R ⟶ U.X),
      u ≫ x = U.adjointAction.act g⁻¹ ((u ≫ a) ≫ K.pair.sectionMap) →
      ∃ w : R ⟶ B.bundle.X, u ≫ w = g⁻¹ * (u ≫ K.groupElement (c := a) j) * g

end Langlands.Ngo
