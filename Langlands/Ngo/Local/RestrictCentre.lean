import Langlands.Ngo.Local.TwistedArcCentre
import Langlands.Ngo.CentralFrameEvaluation
import Langlands.Ngo.CameralFibrePoints
import Langlands.Ngo.CentralizerFrames

/-! # Evaluating central representatives on affine tests of a twisted arc -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped HenselianComponents

namespace Langlands.Ngo.Local
open Cameral

variable {k : Type u} [Field k]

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

variable {G : GroupScheme (Spec (CommRingCat.of k))}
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
  (K : ToralTwist.KostantPair p e A B V W U χ ε)
  {E : Evaluation A K.centralizer}
  {R F : Type u} [CommRing R] [Field F] [Algebra k F]

private theorem restrict_group {T T' : Over S} (s : ρ.F.obj (op T))
    {c : T ⟶ A.base.bundle} (y : Over.mk c.left ⟶ K.centralizer.X)
    (i : T' ⟶ T) {c' : T' ⟶ A.base.bundle}
    (j : Over.mk c'.left ⟶ Over.mk c.left) (hj : j.left = i.left) :
    (B.splitGroupFrame (ρ.F.map i.op s)).symm (K.groupElement (c := c') (j ≫ y)) =
      (Over.map f).map i ≫ (B.splitGroupFrame s).symm (K.groupElement y) := by
  apply (B.splitGroupFrame _).injective
  rw [MulEquiv.apply_symm_apply, B.splitGroupFrame_natural, MulEquiv.apply_symm_apply]
  exact Cameral.Fibre.point_natural U.adjointAction K.pair.sectionMap c y i j hj

private theorem eval_at_point (hc : CentralFrameEvaluationStatement.{u,v,w,u})
    (hg : GoodCharacteristic k p.base) (hn : K.IsCameralEvaluation E)
    (q : Spec (.of R) ⟶ S) (s : ρ.F.obj (op (Over.mk q))) {c : Over.mk q ⟶ A.base.bundle}
    (l : Spec (.of R) ⟶ Spec (.of F)) (hl : q ≫ f = l ≫ Spec.algebraMap k F)
    (y : Over.mk c.left ⟶ K.centralizer.X) (t : Lie.AffinePoints p.torus.toGrp F)
    (ht : t ≫ p.inclusion.hom.hom ∈ (center G).carrier _)
    (hy : ((B.splitGroupFrame s).symm (K.groupElement (c := c) y)).left =
      l ≫ (t ≫ p.inclusion.hom.hom).left)
    {T : Over S} [IsAffine T.left] (i : T ⟶ Over.mk q) {c' : T ⟶ A.base.bundle}
    (j : Over.mk c'.left ⟶ Over.mk c.left) (hj : j.left = i.left)
    (r : Frame A (.id ρ) c') (hs : r.s = ρ.F.map i.op s) (m : characterLattice p.torus) :
    E.eval r (j ≫ y) (.ofAdd (e.weightEquiv m)) =
      Units.map (i.left ≫ l).appTop.hom.toMonoidHom
        (Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom (SplitCharacterPoint.value m t)) := by
  let a : (Over.map f).obj (Over.mk q) ⟶ (algSpec (.of k)).obj (op (CommAlgCat.of k F)) :=
    Over.homMk l hl.symm
  let u := (Over.map f).map i ≫ a
  have hz : (B.splitGroupFrame r.s).symm (K.groupElement (c := c') (j ≫ y)) =
      (u ≫ t) ≫ p.inclusion.hom.hom := by
    rw [hs, restrict_group K s y i j hj]
    apply Over.OverMorphism.ext
    rw [Over.comp_left, hy]
    unfold u
    rw [Category.assoc, Category.assoc, Over.comp_left, Over.comp_left]
    rfl
  have ht' : (u ≫ t) ≫ p.inclusion.hom.hom ∈ (center G).carrier _ := by
    rw [Category.assoc]
    exact (center G).comp_mem u ht
  refine (hc K hg hn r (j ≫ y) (u ≫ t) ht' hz m).trans ?_
  rw [Category.assoc, Gm.pointsEquiv_naturality, eval_constant]
  rfl

set_option maxHeartbeats 1200000 in
/-- A common family of lifts meeting every component, with prescribed evaluation
in every compatible frame over an affine test of the arc. -/
theorem eval_on_arc (hc : CentralFrameEvaluationStatement.{u,v,w,u})
    (h : TwistedArcCentreStatement.{u,v,w}) (hgac : GeometricArcCentreStatement.{u,w})
    (hg : GoodCharacteristic k p.base) (hn : K.IsCameralEvaluation E)
    [Algebra R F] [IsAlgClosed F]
    (q : Spec (.of R) ⟶ S) (s : ρ.F.obj (op (Over.mk q))) (c : Over.mk q ⟶ A.base.bundle)
    (l : Spec (.of R) ⟶ Spec (.of F)) (hl : q ≫ f = l ≫ Spec.algebraMap k F)
    (hr : Spec.algebraMap R F ≫ l = 𝟙 _) :
    let J := (baseChange c.left).obj K.centralizer
    ∀ [Smooth J.X.hom] [IsAffineHom J.X.hom],
    ∃ sec : (Multiplicative (L.X ⧸ Q L) →* Fˣ) → rationalPoints J,
      Function.Surjective (reductionComponent F J ∘ sec) ∧
      ∀ ψ {T : Over S} [IsAffine T.left] (i : T ⟶ Over.mk q) {c' : T ⟶ A.base.bundle}
        (j : Over.mk c'.left ⟶ Over.mk c.left) (_ : j.left = i.left)
        (r : Frame A (.id ρ) c') (_ : r.s = ρ.F.map i.op s) (m : L.X),
        E.eval r (j ≫ baseChangeBasePointsEquiv c.left K.centralizer (sec ψ)) (.ofAdd m) =
          Units.map (i.left ≫ l).appTop.hom.toMonoidHom
            (Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom
              (ψ (.ofAdd ((Q L).mkQ m)))) := by
  intro J _ _
  obtain ⟨sec, hs, ht⟩ := h hgac K hg q s c l hl hr
  refine ⟨sec, hs, ?_⟩
  intro ψ T _ i c' j hj r hr' m
  obtain ⟨t, hcent, hy, hm⟩ := ht ψ
  obtain ⟨m, rfl⟩ := e.weightEquiv.surjective m
  exact (eval_at_point K hc hg hn q s l hl _ t hcent hy i j hj r hr' m).trans
    (by rw [hm])

end Langlands.Ngo.Local
