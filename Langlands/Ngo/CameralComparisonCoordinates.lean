import Langlands.Ngo.CameralRootEvaluation
import Langlands.Ngo.CameralPointNaturality
import Langlands.Ngo.CameralComparison

/-! # Coordinates of a split test and evaluation in a frame -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo.Cameral.FixedChart

section Charts
variable {C : Type u} [CommRing C] {V : Scheme.{u}}
  (i : V ⟶ Spec (CommRingCat.of C)) [IsIso i]

/-- Write global sections in the coordinate ring of an affine presentation. -/
def ringChart : Γ(V, ⊤) ≃+* C :=
  ((asIso i.appTop).symm ≪≫ Scheme.ΓSpecIso (CommRingCat.of C)).commRingCatIsoToRingEquiv

theorem ringChart_symm (x : C) : (ringChart i).symm x = coord i x := rfl

theorem ringChart_apply (x : C) : ringChart i (coord i x) = x :=
  (ringChart i).apply_symm_apply x

theorem ringChart_spec {T : Scheme.{u}} (g : V ⟶ T) :
    g ≫ T.toSpecΓ = i ≫ Spec.map (CommRingCat.ofHom
      ((ringChart i).toRingHom.comp g.appTop.hom)) := by
  apply coord_inj
  rw [coord_spec, coord_post]
  exact RingHom.ext fun x => ((ringChart i).symm_apply_apply (g.appTop.hom x)).symm

end Charts

private def bundle {R : CommRingCat.{u}} {B C : CommAlgCat.{u} R} (φ : B →+* C)
    (hφ : ∀ t, φ (algebraMap R B t) = algebraMap R C t) : B ⟶ C :=
  CommAlgCat.ofHom (show B →ₐ[R] C from { φ with commutes' := hφ })

def testRingMap {R : CommRingCat.{u}} {B C : CommAlgCat.{u} R} (φ : B ⟶ C) : B →+* C :=
  φ.hom.toRingHom

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} (e : RootPairing.Equiv p.rootDatum P)
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {T U : Over S} (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)

abbrev pinnedTest : Test k p.rootDatum :=
  ((algΓ _).obj (Over.mk ((A.splitBaseFrame p e s).symm c).left)).unop

theorem pinned_over : OverEquiv (A := pinnedTest e s c) (C := test s c) e
    (RingEquiv.refl Γ(T.left, ⊤)) := by
  have h : ((A.splitBaseFrame p e s).symm c).left =
      param s c ≫ Spec.map (CommRingCat.ofHom (toralInvariantsEquiv k e).toAlgHom.toRingHom) := by
    change (𝟙 T.left ≫ param s c ≫ _ : T.left ⟶ _) = _
    rw [Category.id_comp]
    rfl
  intro t
  exact DFunLike.congr_fun ((congrArg coord h).trans (coord_post (param s c) _)) t

variable {c} (g : U ⟶ T) (r : Frame A (.id ρ) (g ≫ c)) (hr : r.s = ρ.F.map g.op s)
  {C : Type u} [CommRing C] [Algebra k C]
  (i : (Over.map f).obj U ≅ (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k C)))
  (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] C)
  (hx : ((Over.mapPullbackAdj f).homEquiv U _).symm r.x ≫ (toralSpaceIso k e).hom =
    i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op)

include hx in
theorem lift_coord (b : toralAlgebra k (characterLattice p.torus)) :
    coord (liftMap r) (toralAlgebraEquiv k e b) = coord i.hom.left (x b) := by
  have h : liftMap r ≫ Spec.map (CommRingCat.ofHom (toralAlgebraEquiv k e).toAlgHom.toRingHom) =
      i.hom.left ≫ Spec.map (CommRingCat.ofHom x.toRingHom) := congrArg Over.Hom.left hx
  exact DFunLike.congr_fun (((coord_post _ _).symm.trans (congrArg coord h)).trans
    (coord_post _ _)) b

/-- Restriction to a framed lift, written as a map of tests for the pinning. -/
def pinnedMap (hs : r.s = ρ.F.map g.op s)
    (h : ((Over.mapPullbackAdj f).homEquiv U _).symm r.x ≫ (toralSpaceIso k e).hom =
      i.hom ≫ (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom x).op) :
    pinnedTest e s c ⟶ testAt p.rootDatum x := by
  let φ : pinnedTest e s c →+* C := (ringChart i.hom.left).toRingHom.comp g.left.appTop.hom
  refine bundle (B := pinnedTest e s c) (C := testAt p.rootDatum x) φ ?_
  intro t
  have hc := (eval_compat s g r hs (toralInvariantsEquiv k e t)).symm.trans
    (lift_coord e g r i x h t.val)
  have hh := (congrArg g.left.appTop.hom (pinned_over e s c t)).trans hc
  exact (congrArg (ringChart i.hom.left) hh).trans (ringChart_apply _ _)

include hx hr in
theorem pinnedMap_spec :
    g.left ≫ T.left.toSpecΓ = i.hom.left ≫ Spec.map
      (CommRingCat.ofHom (testRingMap (B := pinnedTest e s c) (C := testAt p.rootDatum x)
        (pinnedMap e s g r i x hr hx))) :=
  ringChart_spec i.hom.left g.left

include hx hr in
theorem joint_pinned (t : coverRing k p.rootDatum (pinnedTest e s c)) :
    joint s g r hr ((pinned_over e s c).cover t) = coord i.hom.left
      (evaluation p.rootDatum x (coverMap (pinnedMap e s g r i x hr hx) t)) := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, RingHom.map_add, ha, hb]
  | tmul b a =>
    rw [OverEquiv.cover_tmul, joint_tmul, OverEquiv.map_tmul, evaluation_tmul,
      RingHom.map_mul, lift_coord e g r i x hx]
    exact congrArg (coord i.hom.left (x b) * ·)
      ((ringChart i.hom.left).symm_apply_apply (g.left.appTop.hom a)).symm

include hx hr in
theorem eval_pinned (z : fixedPoints k p.rootDatum (pinnedTest e s c))
    (l : characterLattice p.torus) :
    Units.map (joint s g r hr).toMonoidHom
      (((pinned_over e s c).points z).val (.ofAdd (e.weightEquiv l))) =
    Units.map i.hom.left.appTop.hom.toMonoidHom
      (Units.map (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom.toMonoidHom
        (Units.map (evaluation p.rootDatum x).toMonoidHom
          (((fixed k p.rootDatum).map (pinnedMap e s g r i x hr hx) z).val (.ofAdd l)))) := by
  refine (congrArg (Units.map (joint s g r hr).toMonoidHom)
    ((pinned_over e s c).points_apply z l)).trans ?_
  exact Units.ext (joint_pinned e s g r hr i x hx (z.val (.ofAdd l)))

end Langlands.Ngo.Cameral.FixedChart
