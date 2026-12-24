import Langlands.Ngo.Hitchin.CameralDiscChart

/-! # Values of the cameral comparison on a formal disc -/

noncomputable section
set_option autoImplicit false
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Hitchin

attribute [local instance] finite_weylGroup

namespace DiscChart

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {K : Type u} [Field K]
  {t : Spec (.of K) ⟶ Spec (.of k)}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {Tw : ToralTwist X.hom ρ act}
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  {J : CommGroupScheme Tw.base.bundle.left}
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  (a : Parameter X (E.twistedBase D) (Over.mk t)) (d : FormalDisc X t)
  (r : LineFrame D (Over.mk d.toCurve))
  (s : ρ.F.obj (op (Over.mk d.toCurve))) [Algebra k K]
  (a₀ : toralInvariants k R →ₐ[k] PowerSeries K) {u : Cameral.Evaluation Tw J.toGrp}

/-- The value of `rootComparison` read through the frame `p` over `U` is the
evaluation of `u` in that frame. -/
theorem rootComparison_joint
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : affinePoints (discGroup E D h a d).toGrp L) {U : Over X.left}
    (g : U ⟶ Cameral.AffineChart.source d.toCurve L)
    (p : Cameral.Frame Tw (.id ρ)
      (g ≫ Cameral.AffineChart.proj d.toCurve L ≫ chart E D a d r))
    (hs : p.s = ρ.F.map g.op (Cameral.AffineChart.sectionAt s L)) (χ : M) :
    u.eval p (Cameral.overParameter g rfl ≫
        baseChangePointsEquiv (chart E D a d r).left J.toGrp _ (untwist E D h a d r L x))
        (.ofAdd χ) =
      Units.map (Cameral.FixedChart.joint (Cameral.AffineChart.sectionAt s L) g p hs).toMonoidHom
        (Units.map ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv).hom.toMonoidHom
          (((rootComparison E D h a d r s a₀ hp he).app L x).val (.ofAdd χ))) := by
  have : IsAffine (Cameral.AffineChart.source d.toCurve L).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  have hM := Cameral.FixedChart.equiv_spec (Cameral.AffineChart.sectionAt s L)
    (u.inFrames (.id ρ) (Cameral.AffineChart.proj d.toCurve L ≫ chart E D a d r)
      (baseChangePointsEquiv (chart E D a d r).left J.toGrp _ (untwist E D h a d r L x))) g p hs χ
  refine hM.trans ?_
  congr 1
  have key : ∀ {A B : CommAlgCat.{u} (CommRingCat.of (toralInvariants k R))} (e : A ≅ B)
      (z : ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).obj A)ˣ),
      Units.map ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          e.inv).hom.toMonoidHom
        (Units.map ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          e.hom).hom.toMonoidHom z) = z := by
    intro A B e z
    apply Units.ext
    change ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map e.hom ≫
      (AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map e.inv).hom z.val = z.val
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    rfl
  refine (key (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp) _).symm.trans ?_
  rfl

omit [Algebra k K] in
/-- Evaluation in a frame only depends on the underlying morphism of the parameter. -/
theorem eval_relabel {T : Over X.left} {c c' : T ⟶ Tw.base.bundle} (e : c = c')
    (p : Cameral.Frame Tw (.id ρ) c) (y : Over.mk c.left ⟶ J.X) (y' : Over.mk c'.left ⟶ J.X)
    (hy : y.left = y'.left) (χ : Multiplicative M) :
    u.eval (p.relabel e) y' χ = u.eval p y χ := by
  subst e
  obtain rfl : y = y' := Over.OverMorphism.ext hy
  rfl

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Ld" => scalarTwist σ D

/-- The point of the twisted group over an affine test of the disc. -/
abbrev testPoint (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : affinePoints (discGroup E D h a d).toGrp L) : test E D a d L ⟶ (h.commGroup (Ld) (Qd)).X :=
  baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _
    (baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp _ x)

/-- The line frame on a test mapping to an affine test of the disc. -/
abbrev testFrame (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L) :
    LineFrame D ((Over.map (E.twistedBase D).hom).obj V) :=
  (r.restrict (proj E D a d L)).restrict ((Over.map (E.twistedBase D).hom).map q)

omit [Algebra k K] in
theorem testFrame_chart (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L) :
    ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V)).left =
      q.left ≫ ((algSpec _).obj (op L)).hom ≫ (chart E D a d r).left :=
  (RegularTorusFrame.chart_basePoint_restrict E D q (r.restrict (proj E D a d L))).symm.trans
    (congrArg (q.left ≫ ·) (chart_proj E D a d r L))

/-- The map from the untwisted test to the affine test of the disc. -/
def discTest (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L) :
    (Over.map Tw.base.bundle.hom).obj
        (Over.mk ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V)).left) ⟶
      Cameral.AffineChart.source d.toCurve L :=
  Over.homMk q.left (by
    have hw := Over.w ((Over.map (E.twistedBase D).hom).map q ≫ proj E D a d L)
    exact hw.trans (Over.w ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V))).symm)

omit [Algebra k K] in
theorem discTest_chart (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L) :
    basePoint (Over.mk ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V)).left) =
      discTest E D a d r L q ≫ Cameral.AffineChart.proj d.toCurve L ≫ chart E D a d r :=
  Over.OverMorphism.ext (testFrame_chart E D a d r L q)

variable {P : Over X.left} (sP : ρ.F.obj (op P)) (f₀ : Over.mk d.toCurve ⟶ P)

/-- The cameral frame of a frame of the twisted cover over a test of the disc, read in the
line frame `r`. -/
def discFrame (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L)
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) :
    Cameral.Frame Tw (.id ρ)
      (discTest E D a d r L q ≫ Cameral.AffineChart.proj d.toCurve L ≫ chart E D a d r) :=
  ((F.untwistTop E D (testFrame E D a d r L q)).cameralTop sP).relabel
    (discTest_chart E D a d r L q)

omit [Algebra k K] in
theorem discFrame_s (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L)
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (hw : F.w = q.left ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left)
    (hsf : ρ.F.map f₀.op sP = s) :
    (discFrame E D a d r sP L q F).s =
      ρ.F.map (discTest E D a d r L q).op (Cameral.AffineChart.sectionAt s L) := by
  have ho : (F.untwistTop E D (testFrame E D a d r L q)).outerPoint =
      discTest E D a d r L q ≫ Cameral.AffineChart.proj d.toCurve L ≫ f₀ :=
    Over.OverMorphism.ext hw
  change ρ.F.map (F.untwistTop E D (testFrame E D a d r L q)).outerPoint.op sP = _
  rw [ho, ← hsf, op_comp, op_comp, ρ.F.map_comp, ρ.F.map_comp]
  rfl

/-- The evaluation in a line frame of a point over a test of the disc is the value of the
root comparison, read through the joint evaluation of the corresponding cameral frame. -/
theorem framedTop_disc
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : affinePoints (discGroup E D h a d).toGrp L)
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L)
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (hw : F.w = q.left ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left)
    (hsf : ρ.F.map f₀.op sP = s) (χ : M) :
    framedTop sP E D u h F (testFrame E D a d r L q) (q ≫ testPoint E D h a d L x) (.ofAdd χ) =
      Units.map (Cameral.FixedChart.joint (Cameral.AffineChart.sectionAt s L)
          (discTest E D a d r L q) (discFrame E D a d r sP L q F)
          (discFrame_s E D a d r s sP f₀ L q F hw hsf)).toMonoidHom
        (Units.map ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv).hom.toMonoidHom
          (((rootComparison E D h a d r s a₀ hp he).app L x).val (.ofAdd χ))) := by
  have hy : (h.coord (Ld) (Qd) V (𝟙 _) (testFrame E D a d r L q)
      (q ≫ testPoint E D h a d L x)).left =
      (Cameral.overParameter (c := Cameral.AffineChart.proj d.toCurve L ≫ chart E D a d r)
          (discTest E D a d r L q) rfl ≫
        baseChangePointsEquiv (chart E D a d r).left J.toGrp _ (untwist E D h a d r L x)).left := by
    refine (congrArg Over.Hom.left (coord_restrict E D h q (r.restrict (proj E D a d L))
      (testPoint E D h a d L x))).trans ?_
    refine (congrArg (q.left ≫ ·) ((GroupDilation.coord_total h (Ld) (Qd) (test E D a d L)
      (r.restrict (proj E D a d L)) _).trans (untwist_left E D h a d r L x).symm)).trans ?_
    rfl
  refine Eq.trans ?_ (rootComparison_joint E D h a d r s a₀ hp he L x (discTest E D a d r L q)
    (discFrame E D a d r sP L q F) (discFrame_s E D a d r s sP f₀ L q F hw hsf) χ)
  exact (eval_relabel (discTest_chart E D a d r L q) _ _ _ hy (.ofAdd χ)).symm

omit [Algebra k K] in
/-- When the toral point of a frame of the twisted cover over a test of the disc factors
through a point `y` of the twisted toral space over `i : Z ⟶ d`, the toral lift of the
corresponding cameral frame is the toral coordinate of `y` in the line frame `r` and the
outer frame `s`. -/
theorem liftMap_discFrame (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L)
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (hw : F.w = q.left ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left)
    (hsf : ρ.F.map f₀.op sP = s)
    {Z : Over X.left} (i : Z ⟶ Over.mk d.toCurve) (y : Z ⟶ E.twistedSpace D)
    (G : (Over.map (E.twistedBase D).hom).obj V ⟶ Z)
    (hG : G ≫ i = (Over.map (E.twistedBase D).hom).map q ≫ proj E D a d L)
    (hb : F.toralPoint = G ≫ y) :
    Cameral.FixedChart.liftMap (discFrame E D a d r sP L q F) =
      G.left ≫ DeltaCodimension.DiscCover.spacePoint E r s i y := by
  let κ : (Over.map Tw.base.bundle.hom).obj
      (Over.mk ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V)).left) ⟶
      (Over.map (E.twistedBase D).hom).obj V :=
    Over.homMk (𝟙 V.left) ((Category.id_comp _).trans
      (Over.w ((Qd).chart (testFrame E D a d r L q) (𝟙 _ ≫ basePoint V))).symm)
  have hj : κ ≫ G ≫ i = discTest E D a d r L q ≫ Cameral.AffineChart.proj d.toCurve L := by
    rw [hG]
    exact Over.OverMorphism.ext (Category.id_comp _)
  have hs : (discFrame E D a d r sP L q F).s = ρ.F.map (κ ≫ G ≫ i).op s := by
    refine (discFrame_s E D a d r s sP f₀ L q F hw hsf).trans ?_
    rw [hj, op_comp, ρ.F.map_comp]
    rfl
  have ht : (F.untwistTop E D (testFrame E D a d r L q)).toralPoint =
      (scalarTwist (.ofGm E.spaceAction) D).chart (r.restrict (κ ≫ G ≫ i)) (κ ≫ G ≫ y) := by
    have h1 : (F.untwistTop E D (testFrame E D a d r L q)).toralPoint =
        κ ≫ (scalarTwist (.ofGm E.spaceAction) D).chart (testFrame E D a d r L q)
          F.toralPoint :=
      Over.OverMorphism.ext (Category.id_comp _).symm
    refine h1.trans ?_
    rw [hb, LineTwist.chart_natural, hG, LineFrame.restrict_comp, LineFrame.restrict_comp,
      Category.assoc]
  have hx : (discFrame E D a d r sP L q F).x =
      E.spaceCoords (r.restrict (κ ≫ G ≫ i)) (ρ.F.map (κ ≫ G ≫ i).op s) (κ ≫ G ≫ y) :=
    congrArg₂ (fun (s' : ρ.F.obj (op _)) z => (Tw.space.chart s').symm z) hs ht
  have hn := DeltaCodimension.DiscCover.spacePoint_natural E r s i y (κ ≫ G)
  rw [Category.assoc, Category.assoc] at hn
  refine Eq.trans ?_ (hn.trans (congrArg (· ≫ _) (Category.id_comp G.left)))
  change (discFrame E D a d r sP L q F).x.left ≫ pullback.fst _ _ = _
  rw [hx]
  rfl

/-- The joint evaluation of the cameral frame of `liftMap_discFrame`, composed with the
identification of the affine test with `L`: toral functions are evaluated at the toral
coordinate of `y`, and functions on the disc test are pulled back along `q`. -/
theorem joint_discFrame_tmul
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {V : Over (E.twistedBase D).left} (q : V ⟶ test E D a d L)
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (hw : F.w = q.left ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left)
    (hsf : ρ.F.map f₀.op sP = s)
    {Z : Over X.left} (i : Z ⟶ Over.mk d.toCurve) (y : Z ⟶ E.twistedSpace D)
    (G : (Over.map (E.twistedBase D).hom).obj V ⟶ Z)
    (hG : G ≫ i = (Over.map (E.twistedBase D).hom).map q ≫ proj E D a d L)
    (hb : F.toralPoint = G ≫ y) (b : toralAlgebra k M) (t' : L) :
    Cameral.FixedChart.joint (Cameral.AffineChart.sectionAt s L) (discTest E D a d r L q)
        (discFrame E D a d r sP L q F) (discFrame_s E D a d r s sP f₀ L q F hw hsf)
      (((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
        (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv).hom
          (b ⊗ₜ[toralInvariants k R] (t' : (Cameral.parameterTest a₀.toRingHom).obj L))) =
      (show Γ(V.left, ⊤) from G.left.appTop.hom
          (Cameral.FixedChart.coord (DeltaCodimension.DiscCover.spacePoint E r s i y) b)) *
        q.left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom t') := by
  have e1 : ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
      (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv).hom
        (b ⊗ₜ[toralInvariants k R] (t' : (Cameral.parameterTest a₀.toRingHom).obj L)) =
      b ⊗ₜ[toralInvariants k R]
        (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv.hom t' :=
    rfl
  rw [e1, Cameral.FixedChart.joint_tmul]
  congr 1
  rw [liftMap_discFrame E D a d r s sP f₀ L q F hw hsf i y G hG hb,
    Cameral.FixedChart.coord_pre]
  rfl

end DiscChart

end Langlands.Ngo.Hitchin
