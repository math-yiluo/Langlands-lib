import Langlands.Ngo.CentralFrameEvaluation
import Langlands.Ngo.CentralFrameEvaluationSplit
import Langlands.Ngo.CameralAgreement
import Langlands.Ngo.CameralComparisonCenter

/-! # Evaluation of a central section in a cameral frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj TensorProduct
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair
open Cameral

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

private theorem eval_constant {C : Type u} [CommRing C] [Algebra k C]
    {T : CommGroupScheme (Spec (.of k))} (t : Lie.AffinePoints T.toGrp C)
    (m : characterLattice T) :
    Units.map (Scheme.ΓSpecIso (.of C)).inv.hom.toMonoidHom
        (SplitCharacterPoint.value m t) =
      Gm.pointsEquiv _ _ (t ≫ (CommGroupScheme.groupHom m).hom.hom) := by
  let g := Gm.pointsEquiv _ _ (t ≫ (CommGroupScheme.groupHom m).hom.hom)
  apply Units.ext
  change (Scheme.ΓSpecIso (.of C)).inv ((Scheme.ΓSpecIso (.of C)).hom g.val) = g.val
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of C)).hom_inv_id g.val

variable {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T : Over S}
  (K : KostantPair p e A B V W U χ ε)
  {E : Evaluation A K.centralizer} {c : T ⟶ A.base.bundle}

set_option maxHeartbeats 1800000 in
/-- In any affine frame where the group element is a central torus point,
the comparison evaluates it by characters of the pinned split maximal torus. -/
theorem evaluation_of_central (hg : GoodCharacteristic k p.base)
    (hE : K.IsCameralEvaluation E) [IsAffine T.left] (r : Frame A (.id ρ) c)
    (y : Over.mk c.left ⟶ K.centralizer.X) (t : (Over.map f).obj T ⟶ p.torus.X)
    (ht : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _)
    (hy : (B.splitGroupFrame r.s).symm (K.groupElement y) = t ≫ p.inclusion.hom.hom)
    (m : characterLattice p.torus) :
    E.eval r y (.ofAdd (e.weightEquiv m)) =
      Gm.pointsEquiv _ _ (t ≫ (CommGroupScheme.groupHom m).hom.hom) := by
  obtain ⟨j, hj, he⟩ := hE
  have : IsAffine ((Over.map f).obj T).left := inferInstanceAs (IsAffine T.left)
  obtain ⟨C, _, _, i, x, hx⟩ := exists_presentation
    (((Over.mapPullbackAdj f).homEquiv T _).symm r.x ≫ (toralSpaceIso k e).hom)
  obtain ⟨z, hz, hval⟩ := he r C i x hx y
  let t' := i.inv ≫ t
  have ht' : t' ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
    unfold t'
    rw [Category.assoc]
    exact (center G).comp_mem i.inv ht
  have hz' : (z ≫ (regularCentralizerInclusion (adjointAction G) ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom = (t' ≫ p.inclusion.hom.hom).left := by
    apply (cancel_epi i.hom.left).mp
    rw [← hz, hy, ← Over.comp_left]
    unfold t'
    rw [Category.assoc i.inv, i.hom_inv_id_assoc]
  have h := central_formula hg K.isCharacteristic K.isKostant (vectorActions G).adjoint_spec hj x
    z t' ht' hz' m
  have hv : Units.map (evaluation p.rootDatum x).toMonoidHom
      ((j.app (testAt p.rootDatum x) z).val (.ofAdd m)) = SplitCharacterPoint.value m t' :=
    Units.ext h
  refine (hval m).trans ?_
  refine (congrArg (Units.map i.hom.left.appTop.hom.toMonoidHom)
    ((congrArg (Units.map (Scheme.ΓSpecIso (.of C)).inv.hom.toMonoidHom) hv).trans
      (eval_constant t' m))).trans ?_
  rw [← Gm.pointsEquiv_naturality, ← Category.assoc]
  unfold t'
  rw [i.hom_inv_id_assoc]

end Langlands.Ngo.ToralTwist.KostantPair

namespace Langlands.Ngo

/-- Twisted evaluation in an affine frame gives the ordinary character values
of the central representative in that frame. -/
theorem centralFrameEvaluation : CentralFrameEvaluationStatement.{u,v,w,z} := by
  intro k _ G _ p χ ε X _ I _ Y _ P e S f D _ ρ a A β B V W U T K E c hg hE _ r y t ht hy m
  exact ToralTwist.KostantPair.evaluation_of_central K hg hE r y t ht hy m

end Langlands.Ngo
