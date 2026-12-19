import Langlands.Ngo.Hitchin.RegularStabilizer
import Langlands.Ngo.Hitchin.LineTwistSheaf
import Langlands.Ngo.KostantRegularHiggs
import Langlands.Ngo.PinnedCentralizer

/-! # The gerbe presentation for the regular action modulo dilation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.SchemeAction
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
open Hitchin

namespace Hitchin.StabilizerEvaluation

/-- The gerbe conditions on the action groupoid presenting the quotient.
Local existence is Zariski local, and arrows exist smooth locally. The band
is the specified smooth affine commutative group via the evaluation. -/
structure IsGerbePresentation {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S}
    {b : SchemeAction G V} {χ : V ⟶ C} {J : GroupScheme C.left}
    (A : StabilizerEvaluation b χ J) (U : V.left.Opens) : Prop where
  invariant : b.IsInvariant χ
  stable : b.IsInvariantOpen U
  local_lift {W : Over S} (c : W ⟶ C) (w : W.left) :
    ∃ (Z : Over S) (i : Z ⟶ W), IsOpenImmersion i.left ∧ w ∈ Set.range i.left ∧
      ∃ x : Z ⟶ V, Set.range x.left ⊆ U ∧ x ≫ χ = i ≫ c
  local_arrow {W : Over S} (x y : W ⟶ V) (hx : Set.range x.left ⊆ U)
      (hy : Set.range y.left ⊆ U) (he : x ≫ χ = y ≫ χ) (w : W.left) :
    ∃ (Z : Over S) (i : Z ⟶ W), Smooth i.left ∧ w ∈ Set.range i.left ∧
      ∃ g : Z ⟶ G.X, b.act g (i ≫ x) = i ≫ y
  affine : IsAffineHom J.X.hom
  smooth : Smooth J.X.hom
  comm : IsCommMonObj J.X
  band : A.IsRegularOn U

end Hitchin.StabilizerEvaluation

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
  {K : KostantPair p e A B V W U χ ε}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (F : LineBundle S)

/-- The stabilizer comparison twisted by the same line bundle on the Lie
scheme, characteristic base and regular centralizer. -/
def Centralizer.lineEvaluation :=
  let Q := K.squareAction hg H.base H.lie
  let h := StabilizerEvaluation.groupDilation H.scaling_spec
  (StabilizerEvaluation.ofSection H.equivariant).twist h
    (scalarTwist (.ofGm H.scaling) F) (scalarTwist Q.base F)
    (StabilizerEvaluation.compatible_ofSection H.equivariant H.scaling_spec)
    Q.equivariant (scalarTwist Q.space F) Q.commutes

end ToralTwist.KostantPair

/-- For each line bundle over the base of the pinned form, the regular
quotient is presented by a locally nonempty and locally connected action
groupoid with the twisted regular centralizer as band. -/
def LineGerbeStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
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
  {K : ToralTwist.KostantPair p e A B V W U χ ε}
  {q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G)}
  (H : K.Centralizer q) (hg : GoodCharacteristic k p.base) (F : LineBundle S),
    (H.lineEvaluation hg F).IsGerbePresentation
      ((scalarTwist (.ofGm H.lie.action) F).twistOpen K.regular)

end Langlands.Ngo
