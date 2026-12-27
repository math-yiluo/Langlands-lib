import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.Local.GeometricArcCentre

/-! # Central representatives over a framed twisted arc -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Local
set_option autoImplicit false

set_option maxHeartbeats 1200000 in
/-- Transfer geometric central representatives across an outer frame. -/
def TwistedArcCentreStatement : Prop :=
  GeometricArcCentreStatement.{u,w} →
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    {L : BasedDatum.{w,u,u}} {e : RootPairing.Equiv p.rootDatum L.datum}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* L.datum.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    (K : ToralTwist.KostantPair p e A B V W U χ ε), GoodCharacteristic k p.base →
  ∀ {R F : Type u} [CommRing R] [Field F] [Algebra R F] [IsAlgClosed F] [Algebra k F]
    (q : Spec (.of R) ⟶ S) (s : ρ.F.obj (op (Over.mk q))) (c : Over.mk q ⟶ A.base.bundle)
    (l : Spec (.of R) ⟶ Spec (.of F)),
    q ≫ f = l ≫ Spec.algebraMap k F →
    Spec.algebraMap R F ≫ l = 𝟙 _ →
    let J := (baseChange c.left).obj K.centralizer
    ∀ [Smooth J.X.hom] [IsAffineHom J.X.hom],
    ∃ sec : (Multiplicative (L.X ⧸ Q L) →* Fˣ) → rationalPoints J,
      Function.Surjective (reductionComponent F J ∘ sec) ∧
      ∀ ψ, ∃ t : Lie.AffinePoints p.torus.toGrp F,
        t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ ∧
        ((B.splitGroupFrame s).symm (K.groupElement (c := c)
          (baseChangeBasePointsEquiv c.left K.centralizer (sec ψ)))).left =
          l ≫ (t ≫ p.inclusion.hom.hom).left ∧
        ∀ m, SplitCharacterPoint.value m t = ψ (.ofAdd ((Q L).mkQ (e.weightEquiv m)))

end Langlands.Ngo.Local
