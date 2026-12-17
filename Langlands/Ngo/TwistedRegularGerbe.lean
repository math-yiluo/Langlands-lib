import Langlands.Ngo.TwistedRegularOrbit
import Langlands.GroupScheme.SectionGerbeCoherence

/-! # The regular adjoint quotient of an outer twist -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

open Langlands.GroupScheme.SchemeAction

/-- On an outer twist the regular characteristic map is smooth. The section
neutralizes the regular adjoint quotient with compatible reindexing. -/
def TwistedRegularGerbeStatement : Prop :=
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
    Smooth (openSubschemeι K.regular ≫ K.pair.characteristic).left ∧
    ∃ (hU : U.adjointAction.IsInvariantOpen K.regular)
      (hε : Set.range K.pair.sectionMap.left ⊆ (K.regular : Set U.X.left)),
      letI := U.adjointAction.onInvariantOpen hU
      (∀ {T : Over S} (c : T ⟶ A.base.bundle),
        NeutralOverParameter U.adjointAction K.pair.characteristic K.pair.sectionMap
          (openSubschemeι K.regular) (liftToOpen K.regular K.pair.sectionMap hε) c) ∧
      Nonempty (SectionGerbeCoherence U.adjointAction K.pair.characteristic K.pair.sectionMap
        (openSubschemeι K.regular) (liftToOpen K.regular K.pair.sectionMap hε))

end Langlands.Ngo
