import Langlands.Ngo.PinnedKostant
import Langlands.Ngo.TwistedRegularGerbe
import Langlands.Ngo.TwistedCentralizerAction
import Langlands.Ngo.TwistedKostantSquare
import Langlands.GroupScheme.SectionScalingPoints

/-! # The regular centralizer attached to a based root datum -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.SchemeAction
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.ActionStabilizer.Scaling
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
namespace ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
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
  (K : KostantPair p e A B V W U χ ε)
  (q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G))

/-- The group on the section, the comparison on the whole Lie scheme and
its actions, with a neutralization on the regular locus. -/
structure Centralizer where
  affine : IsAffineHom (fibreGroup U.adjointAction K.pair.sectionMap).X.hom
  smooth : Smooth (fibreGroup U.adjointAction K.pair.sectionMap).X.hom
  comm : IsCommMonObj (fibreGroup U.adjointAction K.pair.sectionMap).X
  comparison : (baseChange K.pair.characteristic.left).obj
    (fibreGroup U.adjointAction K.pair.sectionMap) ⟶ stabilizerGroup U.adjointAction
  frame : K.IsCentralizerComparison q comparison
  extension : IsSectionExtension U.adjointAction K.pair.characteristic K.pair.sectionMap
    K.regular comparison
  unique : ∀ r, IsSectionExtension U.adjointAction K.pair.characteristic K.pair.sectionMap
    K.regular r → r = comparison
  equivariant : IsEquivariantExtension U.adjointAction K.pair.characteristic K.pair.sectionMap
    comparison
  iso : IsIso ((baseChange K.regular.ι).map comparison)
  twist : ActsOnQuotient U.adjointAction K.pair.characteristic K.pair.sectionMap comparison
  regular_smooth : Smooth (openSubschemeι K.regular ≫ K.pair.characteristic).left
  invariant : U.adjointAction.IsInvariantOpen K.regular
  section_regular : Set.range K.pair.sectionMap.left ⊆ (K.regular : Set U.X.left)
  neutral : letI := U.adjointAction.onInvariantOpen invariant
    ∀ {T : Over S} (c : T ⟶ A.base.bundle),
      NeutralOverParameter U.adjointAction K.pair.characteristic K.pair.sectionMap
        (openSubschemeι K.regular) (liftToOpen K.regular K.pair.sectionMap section_regular) c
  coherence : letI := U.adjointAction.onInvariantOpen invariant
    SectionGerbeCoherence U.adjointAction K.pair.characteristic K.pair.sectionMap
      (openSubschemeι K.regular) (liftToOpen K.regular K.pair.sectionMap section_regular)
  toral : ToralDilation k P
  base : A.Dilation toral
  lie : B.LieDilation V W U
  principal : B.Principal p
  scaling : SchemeAction (Gm S).toGrp (total U.adjointAction K.pair.sectionMap)
  scaling_spec : IsSectionScaling U.adjointAction K.pair.characteristic K.pair.sectionMap
    comparison lie.action base.baseAction scaling
  square {T : Over S} (t : T ⟶ (Gm S).X) (j : T ⟶ total U.adjointAction K.pair.sectionMap) :
    let g := t ≫ principal.cocharacter.hom.hom
    incl (scaling.act (t ^ 2) j) = g * incl j * g⁻¹

variable {K q}

/-- The commutative group scheme over the twisted invariant base. -/
def Centralizer.J (H : K.Centralizer q) : CommGroupScheme A.base.bundle.left :=
  { fibreGroup U.adjointAction K.pair.sectionMap with comm := H.comm }

end ToralTwist.KostantPair

/-- A single split section and comparison work for every base and outer torsor
and for every realization of the pinned form and its invariant base. -/
def PinnedCentralizerStatement : Prop :=
  ∀ (k : Type u) [Field k] (D : BasedDatum.{u,u,u}), GoodCharacteristic k D.base →
    ∃ (χ : vectorScheme (splitGroup D k) ⟶ toralBase k (splitPinning D k).rootDatum)
      (ε : toralBase k (splitPinning D k).rootDatum ⟶ vectorScheme (splitGroup D k))
      (q : (baseChange χ.left).obj (regularCentralizer (adjointAction (splitGroup D k)) ε) ⟶
        universalCentralizer (adjointAction (splitGroup D k))),
      IsCharacteristicMap (splitPinning D k) χ ∧ IsKostantSection (splitPinning D k) χ ε ∧
      IsSectionExtension (adjointAction (splitGroup D k)) χ ε
        (lieRegular (splitPinning D k) (adjointAction (splitGroup D k))) q ∧
      ∀ {S : Scheme.{u}} (f : S ⟶ Spec (CommRingCat.of k))
        (ρ : EtaleRightTorsor S (basedAutomorphisms D.datum D.base)),
        Nonempty (ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) ∧
        Nonempty (PinnedForm D f ρ) ∧
        ∀ (A : ToralTwist f ρ (basedAutomorphisms D.datum D.base).subtype) (B : PinnedForm D f ρ),
          Nonempty (PinnedKostant D χ ε A B) ∧
          ∀ K : PinnedKostant D χ ε A B,
            Nonempty (K.pair.Centralizer (β := (splitOuterEquiv D k).toMonoidHom) q)

end Langlands.Ngo
