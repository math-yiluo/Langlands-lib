import Langlands.Ngo.Hitchin.KostantGeometricProduct
import Langlands.Ngo.Hitchin.MarkedSplitCameral
import Langlands.Ngo.Hitchin.RigidifiedEvaluation

/-! # Rigidification on the pointed base of a Kostant family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w

namespace Langlands.Ngo.Hitchin

/-- Evaluation and representability properties at a mark. For a subgroup
only injectivity and uniqueness of framed morphisms are required. -/
def HasMarkedRigidity {B : Scheme.{u}} (X : Over B) {Y : Over B} {C : Over X.left}
    (J : CommGroupScheme C.left) (c : Parameter X C Y) (z : Y ⟶ X) : Prop :=
    (∀ T : Over Y.left, Function.Injective (markedEvaluation X J c z T)) ∧
    Presheaf.IsSheaf (Scheme.fppfTopology.over Y.left) (rigidifiedClasses X J c z) ∧
    (Nonempty (RigidifiedRepresentation X J c z) ↔
      ∃ L : Over Y.left, Smooth L.hom ∧
        Nonempty (rigidifiedClasses X J c z ≅ (schemeYoneda Y.left).obj L)) ∧
    ∀ (J' : CommGroupScheme C.left) (i : J'.X ⟶ J.X) [Mono i]
      (T : Over Y.left), Function.Injective (markedEvaluation X J' c z T) ∧
        ∀ R L : rigidifiedFiber X J' c z T, Subsingleton (R ⟶ L)

/-- Apply the rigidity conditions to the tautological parameter on the
pointed space of each family, with its fixed mark. -/
def HasPointedRigidity {B : Scheme.{u}} (X : Over B) {T C : Over X.left}
    (rs : C.left.Opens) (π : T ⟶ C) (J : CommGroupScheme C.left) : Prop :=
  ∀ {A : Over B} (a : Parameter X C A) (x : Over.mk (𝟙 B) ⟶ X),
    HasMarkedRigidity X J (pointedParameter X rs a π x) (fixedMark X x (pointedSpace X rs a π x))

/-- On the pointed base, after any change of the ground scheme, evaluation
at the tautological mark is injective for the line-twisted centralizer and
its subgroups. For the full group the rigidified classes form an fppf sheaf
and smooth scheme representability suffices to recover the group model. -/
def KostantPointedEvaluationStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (.of k₀)))
    [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    (D : LineBundle X₀.left)
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced]
    {G : GroupScheme (Spec (.of k₀))} [IsAffineHom G.X.hom] (pin : SplitPinning G)
    (eR : RootPairing.Equiv pin.rootDatum R), GoodCharacteristic k₀ pin.base →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ}
    {α : Θ →* R.Aut} {β : Θ →* pin.basedRootDatumAut},
    (∀ d x, eR.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (eR.weightEquiv x)) →
  ∀ {U : ToralTwist X₀.hom τ α}
    {B : TwistedGroup τ (((GroupScheme.baseChange X₀.hom).mapAut G).comp
      (pin.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {V' : RelativeVector ((GroupScheme.baseChange X₀.hom).obj G)}
    {V'' : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k₀ pin.rootDatum}
    {ε : toralBase k₀ pin.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair pin eR U B V V' V'' χ ε)
    {j : (GroupScheme.baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
      universalCentralizer (adjointAction G)} (C : K.Centralizer j),
  ∀ {S : Scheme.{u}} {b : S ⟶ Spec (.of k₀)} {X : Over S} {q : X.left ⟶ X₀.left},
    IsPullback q X.hom X₀.hom b →
    let E := C.base
    let p := pullback.fst (E.twistedBase D).hom q
    let rs := p ⁻¹ᵁ E.twistedRegular D
    let π := (Over.pullback q).map (E.twistedCover D)
    let J := (CommGroupScheme.baseChange p).obj (C.lineGroup D)
    HasPointedRigidity X (C := (Over.pullback q).obj (E.twistedBase D)) rs π J

end Langlands.Ngo.Hitchin
