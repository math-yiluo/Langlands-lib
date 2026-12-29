import Langlands.Ngo.Hitchin.KostantGeometricProduct
import Langlands.Ngo.Hitchin.UnframedPicardModel
import Langlands.Ngo.Hitchin.PointedAnisotropic
import Langlands.Ngo.Hitchin.CameralRepresentation
import Langlands.Ngo.Hitchin.CoinvariantFiniteness
import Langlands.Ngo.Hitchin.SplitCameralPair
import Langlands.Ngo.Hitchin.ParameterStack
import Langlands.AlgebraicGeometry.Stacks.AlgebraicStack

/-! # Deligne–Mumford Picard fibres for anisotropic cameral monodromy -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.Stacks
open scoped CategoryTheory.MonObj
universe u v w

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- For the line-twisted Kostant centralizer, vanishing of invariant cocharacters
of the component stabilizer bounds sections by a finite étale group. Under the
unframed representability premise the geometric Picard stack is Deligne–Mumford. -/
def KostantPicardDMStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (.of k₀))) [SmoothOfRelativeDimension 1 X₀.hom] [IsProper X₀.hom] [GeometricallyConnected X₀.hom]
    (D : LineBundle X₀.left)
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced]
    {G : GroupScheme (Spec (.of k₀))} [IsAffineHom G.X.hom] (pin : SplitPinning G)
    (eR : RootPairing.Equiv pin.rootDatum R), GoodCharacteristic k₀ pin.base →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ}
    {α : Θ →* R.Aut} {β : Θ →* pin.basedRootDatumAut},
    IsUnit (Nat.card Θ : k₀) →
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
    ∀ (W : U.Weyl) (P₀ : Over X₀.left) [IsFinite P₀.hom] [Etale P₀.hom]
      [Surjective P₀.hom] (s : τ.F.obj (op P₀))
      (hs : ∀ Z : Over X₀.left, Function.Bijective fun t : Z ⟶ P₀ => τ.F.map t.op s),
      let E := C.base
      let π := E.twistedCover D
      let J₀ := C.lineGroup D
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ Spec (.of k₀))
        (a : Parameter X₀ (E.twistedBase D) (Over.mk b))
        (z : Spec (.of Ω) ⟶ (E.twistedSpace D).left) (r : Spec (.of Ω) ⟶ P₀.left)
        (L : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
          Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))),
        IsSplitCameralPair X₀ π (W.deckSections s hs) (W.twistedAction E D)
          (W.twistedAction_invariant E D) a z r L →
        Set.range (z ≫ π.left) ⊆ (E.twistedRegular D : Set _) →
        (letI := latticeAction (cameralRepresentation α); VanishingInvariants N L) →
        SectionsEmbedInFiniteEtale (Over.mk (projection X₀ (Over.mk b))) (centralizer X₀ J₀ a) ∧
        (UnframedPicardPremise.{u} → IsDeligneMumford (parameterStack X₀ J₀ a))

end Langlands.Ngo.Hitchin
