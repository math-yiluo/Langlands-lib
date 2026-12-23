import Langlands.Ngo.Hitchin.TwistedTorusEvaluation
import Langlands.Ngo.Hitchin.CameralPicardDefect
import Langlands.Ngo.Local.RootChart
import Langlands.Ngo.Local.DiscComparison
import Langlands.Ngo.Local.AffineRootChart
import Langlands.Ngo.CameralRootRegular

/-! # The cameral comparison on a formal disc of the curve -/

noncomputable section
set_option autoImplicit false
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.FixedWeil

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  (S : Type u) [CommRing S] [Algebra R S] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))
  {G : GroupScheme (Spec (CommRingCat.of S))}

private theorem range_comp {D : Type*} [Category* D] {M F E : D ⥤ GrpCat.{u}}
    (j : M ⟶ F) (d : F ≅ E) (A : D) {p : E.obj A} (h : d.inv.app A p ∈ Set.range (j.app A)) :
    p ∈ Set.range ((j ≫ d.hom).app A) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, ?_⟩
  change d.hom.app A (j.app A q) = p
  rw [hq]
  exact ConcreteCategory.congr_hom (d.inv_hom_id_app A) p

/-- A comparison into the fixed functor of the restricted test algebras gives
a tangent comparison over `S` once it is injective and lifts the dual points
reducing to the identity. -/
theorem tangentComparison_restrict
    (j : affinePointFunctor G ⟶ AffineWeil.restrictScalars R S ⋙ pointFunctor ρ τ)
    (hinj : ∀ A, Function.Injective (j.app A))
    (hlift : ∀ p : points ρ τ ((AffineWeil.restrictScalars R S).obj (dualTest S)),
      map ρ τ ((AffineWeil.restrictScalars R S).map (reduceTest S)) p = 1 →
      p ∈ Set.range (j.app (dualTest S))) :
    TangentComparison (j ≫ (baseIso S ρ τ).hom) := by
  let d := baseIso S ρ τ
  refine ⟨fun A x y hxy => hinj A ?_, fun p hp => ?_⟩
  · change d.hom.app A (j.app A x) = d.hom.app A (j.app A y) at hxy
    exact (ConcreteCategory.congr_hom (d.hom_inv_id_app A) (j.app A x)).symm.trans
      ((congrArg (fun q => d.inv.app A q) hxy).trans
        (ConcreteCategory.congr_hom (d.hom_inv_id_app A) (j.app A y)))
  · have he := (ConcreteCategory.congr_hom (d.inv.naturality (reduceTest S)) p).symm
    have hq : map ρ τ ((AffineWeil.restrictScalars R S).map (reduceTest S))
        (d.inv.app (dualTest S) p) = 1 := by
      refine he.trans ?_
      change d.inv.app _ (map _ _ (reduceTest S) p) = _
      rw [hp]
      exact map_one _
    exact range_comp j d (dualTest S) (p := p) (hlift _ hq)

end Langlands.GroupScheme.FixedWeil

namespace Langlands.Ngo.Hitchin

section Coordinate

variable {Y : Scheme.{u}} {C : Over Y} {J : GroupScheme C.left} {δ : Dilation C}
  {σ : Dilation ((Over.map C.hom).obj J.X)} (h : GroupDilation J δ σ) {D : LineBundle Y}
  (L : LineTwist σ D) (Q : LineTwist δ D) (Z : Over Q.bundle.left)
  (e : LineFrame D ((Over.map Q.bundle.hom).obj Z))

theorem GroupDilation.coord_total (g : Z ⟶ (h.group L Q).X) :
    (h.coord L Q Z (𝟙 _) e g).left = (L.chart e (h.total L Q Z g)).left := by
  rw [h.coord_left, Category.id_comp (h.total L Q Z g)]

/-- In a line frame, the coordinate of a point of the line twisted group is a
bijection onto the sections of the untwisted group over the untwisted point. -/
theorem GroupDilation.coord_bijective : Function.Bijective (h.coord L Q Z (𝟙 _) e) := by
  constructor
  · intro i j hij
    have he := congrArg Over.Hom.left hij
    rw [h.coord_total, h.coord_total] at he
    have ht := (L.chart e).injective (Over.OverMorphism.ext he)
    have ht' := congrArg Over.Hom.left ht
    exact Over.OverMorphism.ext ht'
  · intro j
    let c := Q.chart e (𝟙 _ ≫ basePoint Z)
    let t := totalPoint (J := J) c j
    let x := (L.chart e).symm t
    have hx : L.chart e x = t := (L.chart e).apply_symm_apply _
    have hp : x ≫ Dilation.Equivariant.map h.overBase L Q = basePoint Z := by
      apply (Q.chart e).injective
      rw [Dilation.Equivariant.map_chart h.overBase L Q, hx]
      have ht : t ≫ basePoint J.X = c := Over.OverMorphism.ext j.w
      rw [ht]
      unfold c
      rw [Category.id_comp]
    have hp' := congrArg Over.Hom.left hp
    let g : Z ⟶ (h.group L Q).X := Over.homMk x.left hp'
    have hg : h.total L Q Z g = x := Over.OverMorphism.ext rfl
    refine ⟨g, Over.OverMorphism.ext ?_⟩
    rw [h.coord_total, hg, hx]
    rfl

/-- The coordinate in a line frame, as an isomorphism of groups. -/
def GroupDilation.coordEquiv :
    (Z ⟶ (h.group L Q).X) ≃* (Over.mk (Q.chart e (𝟙 _ ≫ basePoint Z)).left ⟶ J.X) :=
  MulEquiv.ofBijective (h.coord L Q Z (𝟙 _) e) (h.coord_bijective L Q Z e)

theorem GroupDilation.coordEquiv_left (g : Z ⟶ (h.group L Q).X) :
    (h.coordEquiv L Q Z e g).left = (L.chart e (h.total L Q Z g)).left :=
  h.coord_total L Q Z e g

end Coordinate

/-- Points of a group over `Over.mk f` only depend on `f`. -/
def reindexPoints {Y W : Scheme.{u}} {G : GroupScheme Y} {f f' : W ⟶ Y} (e : f = f') :
    (Over.mk f ⟶ G.X) ≃* (Over.mk f' ⟶ G.X) := by
  subst e
  exact MulEquiv.refl _

theorem reindexPoints_left {Y W : Scheme.{u}} {G : GroupScheme Y} {f f' : W ⟶ Y} (e : f = f')
    (x : Over.mk f ⟶ G.X) : (reindexPoints e x).left = x.left := by
  subst e
  rfl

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

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Ld" => scalarTwist σ D

/-- The point of the twisted base given by the parameter on the disc. -/
def base : Over.mk d.toCurve ⟶ E.twistedBase D :=
  Over.homMk (d.map ≫ a.left) (by rw [Category.assoc, Over.w a]; rfl)

/-- The coordinates of the disc point of the twisted base in the line frame `r`. -/
def chart : Over.mk d.toCurve ⟶ Tw.base.bundle :=
  (Qd).chart r (base E D a d)

/-- The pullback to the disc of the centralizer of the parameter. -/
abbrev discGroup : CommGroupScheme (Spec (.of (PowerSeries K))) :=
  (CommGroupScheme.baseChange d.map).obj (centralizer X (h.commGroup (Ld) (Qd)) a)

/-- An affine test over the disc, regarded over the twisted base. -/
abbrev test (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) :
    Over (E.twistedBase D).left :=
  (Over.map a.left).obj ((Over.map d.map).obj ((algSpec _).obj (op L)))

/-- The structure map of an affine test to the disc, over the curve. -/
def proj (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) :
    (Over.map (E.twistedBase D).hom).obj (test E D a d L) ⟶ Over.mk d.toCurve :=
  Over.homMk ((algSpec _).obj (op L)).hom (by
    change _ ≫ d.map ≫ (family X (Over.mk t)).hom = ((_ ≫ d.map) ≫ a.left) ≫ _
    rw [← Over.w a, Category.assoc, Category.assoc]
    rfl)

theorem base_proj (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) :
    𝟙 _ ≫ basePoint (test E D a d L) = proj E D a d L ≫ base E D a d := by
  ext1
  change 𝟙 _ ≫ ((_ ≫ d.map) ≫ a.left) = _ ≫ d.map ≫ a.left
  rw [Category.id_comp, Category.assoc]
  rfl

theorem chart_proj (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) :
    ((Qd).chart (r.restrict (proj E D a d L)) (𝟙 _ ≫ basePoint (test E D a d L))).left =
      ((algSpec _).obj (op L)).hom ≫ (chart E D a d r).left :=
  congrArg Over.Hom.left ((congrArg (fun x => (Qd).chart (r.restrict (proj E D a d L)) x)
    (base_proj E D a d L)).trans ((Qd).chart_natural r (proj E D a d L) (base E D a d)).symm)

/-- Points of the disc centralizer read in the line frame `r`, as points of
the untwisted group pulled back along `chart`. -/
def untwist (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) :
    affinePoints (discGroup E D h a d).toGrp L ≃*
      affinePoints ((GroupScheme.baseChange (chart E D a d r).left).obj J.toGrp) L :=
  ((((baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp
      ((algSpec _).obj (op L))).trans
    (baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _)).trans
    (h.coordEquiv (Ld) (Qd) (test E D a d L) (r.restrict (proj E D a d L)))).trans
    (reindexPoints (chart_proj E D a d r L))).trans
    (baseChangePointsEquiv (chart E D a d r).left J.toGrp ((algSpec _).obj (op L))).symm

theorem untwist_left (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : affinePoints (discGroup E D h a d).toGrp L) :
    (baseChangePointsEquiv (chart E D a d r).left J.toGrp ((algSpec _).obj (op L))
      (untwist E D h a d r L x)).left =
      ((Ld).chart (r.restrict (proj E D a d L)) (h.total (Ld) (Qd) (test E D a d L)
        (baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _
          (baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp _ x)))).left :=
  (congrArg Over.Hom.left (MulEquiv.apply_symm_apply _ _)).trans
    ((reindexPoints_left (chart_proj E D a d r L)
      (h.coordEquiv (Ld) (Qd) (test E D a d L) (r.restrict (proj E D a d L))
        (baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _
          (baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp _ x)))).trans
      (GroupDilation.coordEquiv_left h (Ld) (Qd) (test E D a d L) (r.restrict (proj E D a d L)) _))

theorem untwist_natural {L L' : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))} (g : L ⟶ L')
    (x : affinePoints (discGroup E D h a d).toGrp L) :
    untwist E D h a d r L' (affinePointMap (discGroup E D h a d).toGrp g x) =
      affinePointMap _ g (untwist E D h a d r L x) := by
  apply (baseChangePointsEquiv (chart E D a d r).left J.toGrp ((algSpec _).obj (op L'))).injective
  let s := (algSpec (CommRingCat.of (PowerSeries K))).map g.op
  let l : test E D a d L' ⟶ test E D a d L := (Over.map a.left).map ((Over.map d.map).map s)
  let m := (Over.map (E.twistedBase D).hom).map l
  let y := baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _
    (baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp _ x)
  have hy : baseChangePointsEquiv a.left (h.commGroup (Ld) (Qd)).toGrp _
      (baseChangePointsEquiv d.map (centralizer X (h.commGroup (Ld) (Qd)) a).toGrp _ (s ≫ x)) =
        l ≫ y := by
    rw [baseChangePointsEquiv_naturality, baseChangePointsEquiv_naturality]
  have ht : h.total (Ld) (Qd) (test E D a d L') (l ≫ y) =
      m ≫ h.total (Ld) (Qd) (test E D a d L) y := Over.OverMorphism.ext rfl
  have hm : m ≫ proj E D a d L = proj E D a d L' := by
    ext1
    exact Over.w s
  have hr : r.restrict (proj E D a d L') = (r.restrict (proj E D a d L)).restrict m :=
    (congrArg r.restrict hm).symm.trans (r.restrict_comp _ _).symm
  have hc := (congrArg (fun e => (Ld).chart e (m ≫ h.total (Ld) (Qd) (test E D a d L) y)) hr).trans
    ((Ld).chart_natural _ m _).symm
  apply Over.OverMorphism.ext
  refine (untwist_left E D h a d r L' _).trans ?_
  refine Eq.trans ?_ (congrArg Over.Hom.left (baseChangePointsEquiv_naturality
    (chart E D a d r).left J.toGrp s (untwist E D h a d r L x))).symm
  refine Eq.trans ?_ (congrArg (s.left ≫ ·) (untwist_left E D h a d r L x)).symm
  refine (congrArg (fun z => ((Ld).chart _ (h.total (Ld) (Qd) _ z)).left) hy).trans ?_
  refine (congrArg (fun z => ((Ld).chart _ z).left) ht).trans ?_
  exact congrArg Over.Hom.left hc

/-- The points of the disc centralizer, read in the line frame `r`, as a natural
isomorphism of affine point functors. -/
def untwistIso : affinePointFunctor (discGroup E D h a d).toGrp ≅
    affinePointFunctor ((GroupScheme.baseChange (chart E D a d r).left).obj J.toGrp) :=
  NatIso.ofComponents (fun L => (untwist E D h a d r L).toGrpIso) (by
    intro L L' g
    apply GrpCat.ext
    intro x
    exact untwist_natural E D h a d r g x)

variable (s : ρ.F.obj (op (Over.mk d.toCurve))) [Algebra k K]
  (a₀ : toralInvariants k R →ₐ[k] PowerSeries K) {u : Cameral.Evaluation Tw J.toGrp}

/-- When the frame `s` of the cameral torsor puts the disc point of the base at
the arc `a₀`, the points of the disc centralizer are the root points of the
pulled back universal cover. -/
def pointIso
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) :
    affinePointFunctor (discGroup E D h a d).toGrp ≅
      Cameral.parameterTest a₀.toRingHom ⋙ Cameral.rootFunctor k R :=
  untwistIso E D h a d r ≪≫ Cameral.AffineChart.pointIso (.id ρ) s (chart E D a d r) a₀.toRingHom hp he

/-- Forget the root condition. -/
def rootComparison
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) :
    affinePointFunctor (discGroup E D h a d).toGrp ⟶
      Cameral.parameterTest a₀.toRingHom ⋙ Cameral.fixed k R :=
  (pointIso E D h a d r s a₀ hp he).hom ≫
    Functor.whiskerLeft (Cameral.parameterTest a₀.toRingHom) (Cameral.inclusion k R)

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N] [R.IsReduced]
  {b : R.Base}

/-- The comparison of the disc centralizer with the fixed Weil group of the
cameral algebra of the arc. -/
def comparison (hg : GoodCharacteristic k b)
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) :
    affinePointFunctor (discGroup E D h a d).toGrp ⟶
      FixedWeil.pointFunctor (Local.cameralAction (Local.extendArc a₀)) (Local.characterAction R) :=
  letI := a₀.toRingHom.toAlgebra
  (rootComparison E D h a d r s a₀ hp he ≫
    (FixedWeil.baseIso (PowerSeries K) (toralInvariantAction k R) (Local.characterAction R)).hom) ≫
    (Local.discCoverIso a₀ hg).hom

theorem tangentComparison_comparison (hg : GoodCharacteristic k b)
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) :
    FixedWeil.TangentComparison (comparison E D h a d r s a₀ hg hp he) := by
  let _ := a₀.toRingHom.toAlgebra
  let e := pointIso E D h a d r s a₀ hp he
  refine FixedWeil.TangentComparison.comp_iso
    (FixedWeil.tangentComparison_restrict (PowerSeries K) _ _ (rootComparison E D h a d r s a₀ hp he)
      ?_ ?_) (Local.discCoverIso a₀ hg)
  · intro A x y hxy
    have h1 : e.hom.app A x = e.hom.app A y := Subtype.ext hxy
    exact (ConcreteCategory.congr_hom (e.hom_inv_id_app A) x).symm.trans
      ((congrArg (fun q => e.inv.app A q) h1).trans
        (ConcreteCategory.congr_hom (e.hom_inv_id_app A) y))
  · intro p hp'
    let A := (AffineWeil.restrictScalars (toralInvariants k R) (PowerSeries K)).obj
      (FixedWeil.dualTest (PowerSeries K))
    let q : (Cameral.rootFunctor k R).obj A := ⟨p, Cameral.mem_rootPoints_dual (PowerSeries K) p hp'⟩
    exact ⟨e.inv.app _ q, congrArg (fun t => (Cameral.inclusion k R).app A t)
      (ConcreteCategory.congr_hom (e.inv_hom_id_app _) q)⟩

theorem isIso_comparison (hg : GoodCharacteristic k b)
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (he : u.IsRoot) (ha : a₀ (rootDiscriminant k R) ≠ 0) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K))
      (comparison E D h a d r s a₀ hg hp he)) := by
  let _ := a₀.toRingHom.toAlgebra
  have h0 : IsUnit (algebraMap (PowerSeries K) (LaurentSeries K) (a₀ (rootDiscriminant k R))) :=
    isUnit_iff_ne_zero.mpr fun h =>
      ha (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h.trans (map_zero _).symm))
  let t := Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K))
    (Functor.whiskerLeft (Cameral.parameterTest a₀.toRingHom) (Cameral.inclusion k R))
  have (C : CommAlgCat.{u} (CommRingCat.of (LaurentSeries K))) : IsIso (t.app C) := by
    let A := (AffineWeil.restrictScalars (toralInvariants k R) (PowerSeries K)).obj
      ((AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)).obj C)
    have hu : IsUnit (algebraMap (toralInvariants k R) A (rootDiscriminant k R)) :=
      h0.map (algebraMap (LaurentSeries K) C)
    rw [ConcreteCategory.isIso_iff_bijective]
    change Function.Bijective (Cameral.rootPoints k R A).subtype
    exact ⟨Subtype.val_injective, fun x => ⟨⟨x, Cameral.mem_rootPoints_of_unit hg hu x⟩, rfl⟩⟩
  have : IsIso t := NatIso.isIso_of_isIso_app t
  unfold comparison rootComparison
  simp only [Functor.whiskerLeft_comp]
  infer_instance

end DiscChart

end Langlands.Ngo.Hitchin
