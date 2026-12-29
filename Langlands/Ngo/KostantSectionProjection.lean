import Langlands.Ngo.CentralizerSectionFrame
import Langlands.Ngo.TwistedCentralizerStructureProof
import Langlands.Ngo.CameralTwistedComparison

/-! # The projection of a transported section of a Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair
open TwistedGroup

section
variable {S : Scheme.{u}} {G : GroupScheme S} {Z C R : Over S} (b : SchemeAction G Z)

private theorem inclusion_projection (x : R ⟶ Z) :
    (fibreInclusion b x).hom.hom.left ≫ pullback.fst G.X.hom R.hom =
      pullback.fst (stabilizerGroup b).X.hom x.left ≫ (stabGroup b).left := by
  change (((baseChange x.left).map (stabilizerHom b)).hom.hom.left ≫
    (Descent.pullbackComparison Z.hom x.left R.hom x.w G).hom.hom.hom.left) ≫ _ = _
  rw [Category.assoc, Descent.pullbackComparison_hom_fst]
  have h : ((baseChange x.left).map (stabilizerHom b)).hom.hom.left ≫
       pullback.fst ((baseChange Z.hom).obj G).X.hom x.left =
       pullback.fst (stabilizerGroup b).X.hom x.left ≫ (stabIncl b).left := pullback.lift_fst _ _ _
  rw [← Category.assoc, h, Category.assoc, stabIncl_left_fst]

private theorem iterated_projection (ε : C ⟶ Z) (x : R ⟶ C) (v : R ⟶ Z)
    (h : x.left ≫ ε.left = v.left)
    (z : Over.mk (𝟙 R.left) ⟶ ((baseChange x.left).obj (fibreGroup b ε)).X) :
    (overSection G R ((z ≫ (Descent.pullbackComparison ε.left x.left v.left h
      (stabilizerGroup b)).hom.hom.hom) ≫ (fibreInclusion b v).hom.hom)).left =
      (baseChangeBasePointsEquiv x.left (fibreGroup b ε) z ≫ (fibreInclusion b ε).hom.hom).left ≫
        pullback.fst G.X.hom C.hom := by
  simp only [overSection_left, Over.comp_left, baseChangeBasePointsEquiv_left, Category.assoc,
    inclusion_projection]
  exact congrArg (z.left ≫ ·) (Descent.pullbackComparison_hom_fst_assoc ε.left x.left v.left h
    (stabilizerGroup b) (stabGroup b).left)

private theorem iterated_projection_inv (ε : C ⟶ Z) (x : R ⟶ C) (v : R ⟶ Z)
    (h : x.left ≫ ε.left = v.left)
    (z : Over.mk (𝟙 R.left) ⟶ (fibreGroup b v).X) :
    (baseChangeBasePointsEquiv x.left (fibreGroup b ε)
      (z ≫ (Descent.pullbackComparison ε.left x.left v.left h (stabilizerGroup b)).inv.hom.hom) ≫
        (fibreInclusion b ε).hom.hom).left ≫ pullback.fst G.X.hom C.hom =
      (overSection G R (z ≫ (fibreInclusion b v).hom.hom)).left := by
  rw [← iterated_projection b ε x v h, Category.assoc z, ← Grp.comp_hom_hom, Iso.inv_hom_id,
    Grp.id_hom_hom, Category.comp_id]

end

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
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

private theorem groupElement_left {c : T ⟶ A.base.bundle}
    (y : Over.mk c.left ⟶ K.centralizer.X) :
    (K.groupElement y).left = (y ≫ (fibreInclusion U.adjointAction K.pair.sectionMap).hom.hom).left ≫
      pullback.fst B.bundle.X.hom A.base.bundle.hom := by
  change 𝟙 T.left ≫ _ = _
  rw [Category.id_comp]
  rfl

set_option maxHeartbeats 1600000 in
/-- The isomorphism of section centralizers identifies the two ambient projections
via the group frame. -/
theorem sectionGroupIso_projection (s : ρ.F.obj (op T))
    (x : (Over.map f).obj T ⟶ toralBase k p.rootDatum)
    (z : Over.mk (𝟙 T.left) ⟶ ((baseChange x.left).obj
      (regularCentralizer (adjointAction G) ε)).X) :
    let c := A.splitBaseFrame p e s x
    let y := baseChangeBasePointsEquiv c.left K.centralizer (z ≫ (K.sectionGroupIso s x).hom.hom.hom)
    ((B.splitGroupFrame s).symm (K.groupElement (c := c) y)).left =
      (baseChangeBasePointsEquiv x.left (regularCentralizer (adjointAction G) ε) z ≫
        (regularCentralizerInclusion (adjointAction G) ε).hom.hom).left ≫
        pullback.fst G.X.hom (toralBase k p.rootDatum).hom := by
  intro c y
  let d := Descent.pullbackComparison ε.left x.left (x ≫ ε).left rfl
    (stabilizerGroup (adjointAction G))
  let z' := z ≫ d.hom.hom.hom
  have he : K.groupElement (c := c) y = B.splitGroupFrame s (overSection G ((Over.map f).obj T)
      (z' ≫ (fibreInclusion (adjointAction G) (x ≫ ε)).hom.hom)) := by
    rw [← B.centralizer_overSection V W U s (x ≫ ε) z']
    apply Over.OverMorphism.ext
    rw [groupElement_left]
    let v := B.splitLieFrame V W U s (x ≫ ε)
    let h : c.left ≫ K.pair.sectionMap.left = v.left := congrArg Over.Hom.left (K.section_frame s x)
    let w := z' ≫ (B.centralizerIso V W U s (x ≫ ε)).hom.hom.hom
    let d' := Descent.pullbackComparison K.pair.sectionMap.left c.left v.left h
      (stabilizerGroup U.adjointAction)
    have hy : y = baseChangeBasePointsEquiv c.left K.centralizer (w ≫ d'.inv.hom.hom) := by
      unfold y w z'
      rw [Category.assoc, Category.assoc]
      rfl
    rw [hy]
    refine (iterated_projection_inv U.adjointAction K.pair.sectionMap c v h w).trans ?_
    unfold w
    rw [Category.assoc]
  rw [he, MulEquiv.symm_apply_apply]
  exact iterated_projection (adjointAction G) ε x (x ≫ ε) rfl z

end Langlands.Ngo.ToralTwist.KostantPair
