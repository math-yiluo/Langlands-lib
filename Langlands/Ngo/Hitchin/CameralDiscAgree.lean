import Langlands.Ngo.Hitchin.TorusEvaluationCover
import Langlands.Ngo.Hitchin.TwistedTorusEvaluation
import Langlands.Ngo.Hitchin.CameralDiscValue
import Langlands.Ngo.DeltaCodimension.FramedCoverPoint

/-! # The glued evaluation on the normalized cameral cover of a formal disc

Following Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8, this module
computes the cover character of a point of the regular centralizer, restricted along
a map `fN` from the normalized cameral cover of a formal disc: it is the comparison
`DiscChart.comparison` of the disc centralizer with the fixed Weil group of the
cameral algebra of the disc, followed by the normalization map
(`AdaptedFrames.coverValue_disc`). The steps are the restriction of cover characters
along a map from an affine scheme (`TorusEvaluation.coverValue_normal`), the value
of the glued evaluation on a test of the disc (`AdaptedFrames.evaluation_disc`), and
the joint evaluation of the cameral frame given by `fN` (`DiscChart.joint_normal`).
-/

noncomputable section
set_option autoImplicit false
universe u v w z d e f
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

section Restrict

variable {Y Z : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y) {B' : Type u} [CommRing B'] [Algebra R B']
  (f : Spec (CommRingCat.of B') ⟶ Z)
  (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀)

/-- Restricting functions on the pulled back cover of an algebra test `A'` along
`f ⊗ id` is pulling back along the induced map from `Spec (B' ⊗ A')`. -/
theorem tensorSections_restrict (A' : CommAlgCat.{u} (CommRingCat.of R))
    (k : Spec (CommRingCat.of (B' ⊗[R] A')) ⟶ pullback (algebraTest b₀ A').hom p)
    (hk₁ : k ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight.toRingHom : A' →+* B' ⊗[R] A')))
    (hk₂ : k ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : B' →+* B' ⊗[R] A')) ≫ f)
    (z : Γ(((Over.pullback p).obj (algebraTest b₀ A')).left, ⊤)) :
    Algebra.TensorProduct.map (coverRestrict p b₀ f hf) (AlgHom.id R A')
        (tensorSections (isPullback_cover p b₀) A' z) =
      (Scheme.ΓSpecIso (CommRingCat.of (B' ⊗[R] A'))).hom (k.appTop z) := by
  have key : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map
        (coverRestrict p b₀ f hf) (AlgHom.id R A')).toRingHom) ≫
        (tensorIso (isPullback_cover p b₀) A').hom = k := by
    apply pullback.hom_ext
    · rw [Category.assoc, tensorIso_hom_fst (isPullback_cover p b₀) A', hk₁, ← Spec.map_comp]
      congr 1
      ext a
      simp
    · rw [Category.assoc, tensorIso_hom_snd (isPullback_cover p b₀) A', hk₂,
        ← Spec.map_comp_assoc]
      have e : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
            coverAlgebra p b₀ →+* coverAlgebra p b₀ ⊗[R] A') ≫
          CommRingCat.ofHom (Algebra.TensorProduct.map
            (coverRestrict p b₀ f hf) (AlgHom.id R A')).toRingHom =
          CommRingCat.ofHom (coverRestrict p b₀ f hf).toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
              B' →+* B' ⊗[R] A') := by
        ext c
        simp
      rw [e, Spec.map_comp, Category.assoc, coverRestrict_spec]
  rw [tensorSections_apply]
  have := congrArg (fun m => m.appTop z) key
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
  refine Eq.trans ?_ (congrArg (fun w => (Scheme.ΓSpecIso _).hom w) this)
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Algebra.TensorProduct.map
      (coverRestrict p b₀ f hf) (AlgHom.id R A')).toRingHom))) _).symm

end Restrict

namespace TorusEvaluation

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {π : T ⟶ C} {J₀ : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  {a : Parameter X C A} (ev : TorusEvaluation X π P J₀ M a)
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)
  {R' : Type u} [CommRing R'] (b₀ : Spec (CommRingCat.of R') ⟶ (family X A).left)
  {B' : Type u} [CommRing B'] [Algebra R' B'] (fN : Spec (CommRingCat.of B') ⟶ Z)
  (hfN : fN ≫ ν ≫ (splitCameralCover X P π a).hom =
    Spec.map (CommRingCat.ofHom (algebraMap R' B')) ≫ b₀)
  (A' : CommAlgCat.{u} (CommRingCat.of R'))

/-- The test `Spec (B' ⊗ A')` of the curve, through `Spec B'`. -/
abbrev normalTest : Over (family X A).left :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : B' →+* B' ⊗[R'] A')) ≫ fN ≫ ν ≫
      (splitCameralCover X P π a).hom)

/-- The lift of `normalTest` to `Z` through `fN`. -/
def normalLift : normalTest ν fN A' ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom) :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : B' →+* B' ⊗[R'] A')) ≫ fN)
    (Category.assoc _ _ _)

/-- The frame of the cameral cover over `normalTest` given by the lift through `fN`. -/
def normalFrame : RegularTorusFrame ⊤ π P ((Over.map a.left).obj (normalTest ν fN A')) :=
  RegularTorusFrame.ofLift ν (range_subset_regularOpen_top _) (normalLift ν fN A')

/-- The projection of `normalTest` to the algebra test `Spec A'`. -/
def normalPoint : normalTest ν fN A' ⟶ algebraTest b₀ A' :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : A' →+* B' ⊗[R'] A'))) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R' A')) ≫ b₀ = _ ≫ fN ≫ ν ≫ _
    rw [hfN, ← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    ext r
    exact (Algebra.TensorProduct.includeRight.commutes r).trans
      (Algebra.TensorProduct.algebraMap_apply r))

/-- The map from `normalTest` to the base change of the algebra test to `Z`. -/
def normalHom : normalTest ν fN A' ⟶ coverTest ν (algebraTest b₀ A') :=
  Over.homMk (pullback.lift (normalPoint ν b₀ fN hfN A').left (normalLift ν fN A').left
      ((Over.w (normalPoint ν b₀ fN hfN A')).trans (Over.w (normalLift ν fN A')).symm)) (by
    change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ (ν ≫ (splitCameralCover X P π a).hom) = _
    rw [pullback.lift_snd_assoc]
    exact Over.w (normalLift ν fN A'))

variable [IsAffineHom (ν ≫ (splitCameralCover X P π a).hom)]

/-- Restricted along `fN ⊗ id`, the cover character of a point is the evaluation
in the frame given by `fN`. -/
theorem coverValue_normal (x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X)
    (m : Multiplicative M) :
    Algebra.TensorProduct.map (coverRestrict _ b₀ fN hfN) (AlgHom.id R' A')
        (tensorSections (isPullback_cover _ b₀) A'
          (coverValue ev ν (algebraTest b₀ A') x m).val) =
      (Scheme.ΓSpecIso (CommRingCat.of (B' ⊗[R'] A'))).hom
        (ev.ev (normalFrame ν fN A') (normalPoint ν b₀ fN hfN A' ≫ x) m).val := by
  refine (tensorSections_restrict (ν ≫ (splitCameralCover X P π a).hom) b₀ fN hfN A'
    (normalHom ν b₀ fN hfN A').left (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    _).trans ?_
  refine congrArg (fun w => (Scheme.ΓSpecIso (CommRingCat.of (B' ⊗[R'] A'))).hom w) ?_
  have h1 : normalHom ν b₀ fN hfN A' ≫ coverProj ν (algebraTest b₀ A') =
      normalPoint ν b₀ fN hfN A' :=
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have h2 : normalHom ν b₀ fN hfN A' ≫ coverSheet ν (algebraTest b₀ A') = normalLift ν fN A' :=
    Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have h3 : (coverFrame ν (algebraTest b₀ A')).restrict
      ((Over.map a.left).map (normalHom ν b₀ fN hfN A')) = normalFrame ν fN A' :=
    (RegularTorusFrame.ofLift_restrict ν (range_subset_regularOpen_top _)
      (coverSheet ν (algebraTest b₀ A')) (normalHom ν b₀ fN hfN A')
      (range_subset_regularOpen_top _)).symm.trans
      (congrArg (fun l => RegularTorusFrame.ofLift ν (range_subset_regularOpen_top _) l) h2)
  have e5 : normalHom ν b₀ fN hfN A' ≫ coverProj ν (algebraTest b₀ A') ≫ x =
      normalPoint ν b₀ fN hfN A' ≫ x := by
    rw [← Category.assoc, h1]
  have hn := ev.natural (coverFrame ν (algebraTest b₀ A')) (normalHom ν b₀ fN hfN A')
    (coverProj ν (algebraTest b₀ A') ≫ x) m.toAdd
  exact (congrArg Units.val hn).symm.trans
    (congrArg₂ (fun Fr y => (ev.ev Fr y m).val) h3 e5)

end TorusEvaluation

section Adapted

variable {B : Scheme.{u}} {X : Over B} {C : Over X.left} {A : Over B}
  {rs : C.left.Opens} {a : Parameter X C A} {D : LineBundle X.left}
  (Fr : AdaptedFrames rs a D)

namespace AdaptedFrames

/-- On a test inside the open `W i` the prescribed frame is the frame of `W i`,
unless the test lies in the regular open. -/
theorem chosen_eq_frameAt (i : Fr.index) {U : Over (family X A).left}
    (hi : Set.range U.hom ⊆ Fr.W i) (hU : Fr.Admissible U) :
    Set.range U.hom ⊆ regularOpen X rs a ∨ Fr.chosen hU = Fr.frameAt i (Fr.toOpen i hi) := by
  classical
  by_cases hreg : Set.range U.hom ⊆ regularOpen X rs a
  · exact Or.inl hreg
  right
  obtain ⟨y, hy, hny⟩ := Set.not_subset.mp hreg
  have hi' : ∃ j, Set.range U.hom ⊆ Fr.W j := ⟨i, hi⟩
  have heq : hi'.choose = i := by
    by_contra hne
    exact hny (Fr.disjoint _ _ hne ⟨hi'.choose_spec hy, hi hy⟩)
  unfold chosen
  rw [dite_eq_left hi']
  exact Fr.frameAt_congr heq _ _

end AdaptedFrames

end Adapted

section Glue

attribute [local instance] finite_weylGroup

variable {B : Scheme.{u}} {X : Over B} {k : Type u} [Field k]
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {f : X.left ⟶ Spec (.of k)} {Tw : ToralTwist f ρ act}
  {P : Over X.left} (s : ρ.F.obj (op P))
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  {J : CommGroupScheme Tw.base.bundle.left} (u : Cameral.Evaluation Tw J.toGrp)
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  {A : Over B} {a : Parameter X (E.twistedBase D) A}
  (Fr : AdaptedFrames (E.twistedRegular D) a D)
  (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
  (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s) (W : Tw.Weyl)

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Ld" => scalarTwist σ D

namespace AdaptedFrames

/-- On a test inside the open `W i`, the glued evaluation is the evaluation in the
line frame of `W i`. -/
theorem evaluation_ev_of_subset {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) (i : Fr.index)
    (hi : Set.range V.hom ⊆ Fr.W i) :
    (Fr.evaluation s E D u h he hd ht hs W).ev F g =
      framedTop s E D u h F ((Fr.frameAt i (Fr.toOpen i hi)).restrict (parameterOver a V))
        (GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp V g) := by
  have hp : Fr.Admissible V := Or.inr ⟨i, hi⟩
  have key := Fr.globalHom_spec s E D u h he hd ht hs W F g (𝟙 V) hp
  refine Eq.trans ?_ (key.trans ?_)
  · refine MonoidHom.ext fun m => Units.ext ?_
    rw [Fr.evaluation_ev s E D u h he hd ht hs W F g]
    simp
  have hF : F.restrict ((Over.map a.left).map (𝟙 V)) = F :=
    RegularTorusFrame.ext_fields (by simp [RegularTorusFrame.restrict])
      (by simp [RegularTorusFrame.restrict])
  have hg : GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp V (𝟙 V ≫ g) =
      GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp V g := by
    rw [Category.id_comp]
  rcases Fr.chosen_eq_frameAt i hi hp with hreg | hc
  · exact framedTop_congr_regular s E D u h he hd ht hs W (range_subset_regular hreg) _ _ hF hg
  · exact framedTop_congr s E D u h hF
      (congrArg (fun e => e.restrict (parameterOver a V)) hc) hg

end AdaptedFrames

end Glue

section Disc

attribute [local instance] finite_weylGroup

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {K : Type u} [Field K]
  {t : Spec (.of K) ⟶ Spec (.of k)}
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {Tw : ToralTwist X.hom ρ act}
  {dl : ToralDilation k R} (E : Tw.Dilation dl) (D : LineBundle X.left)
  {J : CommGroupScheme Tw.base.bundle.left}
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  {a : Parameter X (E.twistedBase D) (Over.mk t)} (d : FormalDisc X t)
  {P : Over X.left} (sP : ρ.F.obj (op P)) (f₀ : Over.mk d.toCurve ⟶ P)
  (s : ρ.F.obj (op (Over.mk d.toCurve))) (hsf : ρ.F.map f₀.op sP = s)
  (u : Cameral.Evaluation Tw J.toGrp)
  (Fr : AdaptedFrames (E.twistedRegular D) a D)

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Ld" => scalarTwist σ D

namespace AdaptedFrames

/-- The line frame on a formal disc inside the open `W i`. -/
def discLineFrame (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i) :
    LineFrame D (Over.mk d.toCurve) :=
  Fr.frameAt i (U := Over.mk d.map) (Fr.toOpen i hdi)

/-- On a test of the disc inside `W i`, the line frame of `W i` is the restriction of
the line frame of the disc. -/
theorem restrict_frameAt_eq_testFrame (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K))) {V : Over (family X (Over.mk t)).left}
    (q : V ⟶ (Over.map d.map).obj ((algSpec _).obj (op L))) (hi : Set.range V.hom ⊆ Fr.W i) :
    (Fr.frameAt i (Fr.toOpen i hi)).restrict (parameterOver a V) =
      DiscChart.testFrame E D a d (discLineFrame E D d Fr i hdi) L ((Over.map a.left).map q) := by
  have hm : parameterOver a V ≫ (Over.map (family X (Over.mk t)).hom).map (Fr.toOpen i hi) =
      (Over.map (E.twistedBase D).hom).map ((Over.map a.left).map q) ≫
        DiscChart.proj E D a d L ≫
          (Over.map (family X (Over.mk t)).hom).map (Fr.toOpen (U := Over.mk d.map) i hdi) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (Fr.W i).ι).mp
    change (𝟙 _ ≫ IsOpenImmersion.lift (Fr.W i).ι V.hom _) ≫ (Fr.W i).ι =
      (q.left ≫ ((algSpec _).obj (op L)).hom ≫ IsOpenImmersion.lift (Fr.W i).ι d.map _) ≫
        (Fr.W i).ι
    rw [Category.id_comp, IsOpenImmersion.lift_fac, Category.assoc, Category.assoc,
      IsOpenImmersion.lift_fac]
    exact (Over.w q).symm
  exact (LineFrame.restrict_comp _ _ _).trans
    ((congrArg (fun m => (Fr.frame i).restrict m) hm).trans
      ((congrArg (fun e => e.restrict ((Over.map (E.twistedBase D).hom).map
        ((Over.map a.left).map q))) (LineFrame.restrict_comp _ _ _)).trans
        (LineFrame.restrict_comp _ _ _)).symm)

variable [Algebra k K] (a₀ : toralInvariants k R →ₐ[k] PowerSeries K)
  (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
  (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op sP) (W : Tw.Weyl)

/-- On a test of a formal disc inside `W i`, the glued evaluation is the value of
the root comparison of the disc in the line frame of `W i`, read through the joint
evaluation of the corresponding cameral frame. -/
theorem evaluation_disc (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (hp : Cameral.FixedChart.param s (DiscChart.chart E D a d (discLineFrame E D d Fr i hdi)) =
      Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (hr : u.IsRoot) (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    (x : affinePoints (DiscChart.discGroup E D h a d).toGrp L)
    {V : Over (family X (Over.mk t)).left}
    (q : V ⟶ (Over.map d.map).obj ((algSpec _).obj (op L)))
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (hw : F.w = q.left ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left) (χ : M) :
    (Fr.evaluation sP E D u h he hd ht hs W).ev F
        (q ≫ baseChangePointsEquiv d.map (centralizer X (h.commGroup Ld Qd) a).toGrp _ x)
        (.ofAdd χ) =
      Units.map (Cameral.FixedChart.joint (Cameral.AffineChart.sectionAt s L)
          (DiscChart.discTest E D a d (discLineFrame E D d Fr i hdi) L ((Over.map a.left).map q))
          (DiscChart.discFrame E D a d (discLineFrame E D d Fr i hdi) sP L
            ((Over.map a.left).map q) F)
          (DiscChart.discFrame_s E D a d (discLineFrame E D d Fr i hdi) s sP f₀ L
            ((Over.map a.left).map q) F hw hsf)).toMonoidHom
        (Units.map ((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          (Cameral.AffineChart.testIso (.id ρ) s
            (DiscChart.chart E D a d (discLineFrame E D d Fr i hdi)) a₀.toRingHom L hp).inv).hom.toMonoidHom
          (((DiscChart.rootComparison E D h a d (discLineFrame E D d Fr i hdi) s a₀ hp hr).app
            L x).val (.ofAdd χ))) := by
  have hi : Set.range V.hom ⊆ Fr.W i := fun y hy => by
    obtain ⟨v, rfl⟩ := AdaptedFrames.range_subset q hy
    exact hdi ⟨((algSpec _).obj (op L)).hom v, (Scheme.Hom.comp_apply _ _ v).symm⟩
  refine (DFunLike.congr_fun (Fr.evaluation_ev_of_subset sP E D u h he hd ht hs W F _ i hi)
    (.ofAdd χ)).trans ?_
  refine (DFunLike.congr_fun (framedTop_congr sP E D u h rfl
    (restrict_frameAt_eq_testFrame E D d Fr i hdi L q hi)
    (baseChangePointsEquiv_naturality a.left _ q _)) (.ofAdd χ)).trans ?_
  exact DiscChart.framedTop_disc E D h a d (discLineFrame E D d Fr i hdi) s a₀ sP f₀ hp hr L x
    ((Over.map a.left).map q) F hw hsf χ

end AdaptedFrames

open private Langlands.Ngo.Cameral.AffineChart.spec_coord from Langlands.Ngo.Local.AffineRootChart

namespace DiscChart

/-- The two projections from `Spec (B' ⊗ L)` to the disc agree. -/
theorem tensor_projection (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))
    {B' : Type u} [CommRing B'] [Algebra (PowerSeries K) B'] :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        B' →+* B' ⊗[PowerSeries K] L)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) B')) =
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        L →+* B' ⊗[PowerSeries K] L)) ≫ ((algSpec _).obj (op L)).hom := by
  change _ = _ ≫ Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K) L))
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext z
  change algebraMap (PowerSeries K) B' z ⊗ₜ[PowerSeries K] (1 : L) =
    (1 : B') ⊗ₜ[PowerSeries K] algebraMap (PowerSeries K) L z
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

end DiscChart

variable [Algebra k K] (a₀ : toralInvariants k R →ₐ[k] PowerSeries K)
  [Module.Finite (PowerSeries K) (Local.cameralAlgebra (Local.extendArc a₀))]
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P (E.twistedCover D) a).left)
  (fN : Spec (CommRingCat.of (Local.normalizedCameral (Local.extendArc a₀))) ⟶ Z)
  (hfN : fN ≫ ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom =
    Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K)
      (Local.normalizedCameral (Local.extendArc a₀)))) ≫ d.map)
  (L : CommAlgCat.{u} (CommRingCat.of (PowerSeries K)))

namespace DiscChart

/-- The inclusion `B' → B' ⊗ L` of the left factor, as a map of commutative rings. -/
abbrev leftInclusion (B' : Type u) [CommRing B'] [Algebra (PowerSeries K) B'] :
    CommRingCat.of B' ⟶ CommRingCat.of (B' ⊗[PowerSeries K] L) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom

/-- The inclusion `L → B' ⊗ L` of the right factor, as a map of commutative rings. -/
abbrev rightInclusion (B' : Type u) [CommRing B'] [Algebra (PowerSeries K) B'] :
    CommRingCat.of L ⟶ CommRingCat.of (B' ⊗[PowerSeries K] L) :=
  CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom

/-- The normalization of the cameral cover of the disc lies over the disc. -/
@[reassoc]
theorem normalization_projection :
    Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) =
      Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K)
        (Local.normalizedCameral (Local.extendArc a₀)))) := by
  change Spec.map (CommRingCat.ofHom (Local.normalizationMap (Local.extendArc a₀)).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries K)
      (Local.cameralAlgebra (Local.extendArc a₀)))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact (Local.normalizationMap (Local.extendArc a₀)).comp_algebraMap

/-- Through the normalization, the two projections from `Spec (B' ⊗ L)` to the disc
agree, where `B'` is the normalized cameral algebra. -/
@[reassoc]
theorem normal_tensor_projection :
    Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) =
    Spec.map (rightInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
      ((algSpec _).obj (op L)).hom :=
  (whisker_eq _ (normalization_projection a₀)).trans (tensor_projection L)

/-- The outer frame of the frame given by a map `fN` from the normalized cameral
algebra which lies over `f₀`. -/
theorem normalFrame_w
    (hsnd : fN ≫ ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
        pullback.fst P.hom (family X (Over.mk t)).hom =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ f₀.left) :
    (TorusEvaluation.normalFrame ν fN L).w =
      ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L)).left ≫
        ((algSpec _).obj (op L)).hom ≫ f₀.left := by
  change (Spec.map _ ≫ fN) ≫ ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
      pullback.fst P.hom (family X (Over.mk t)).hom =
    Spec.map _ ≫ ((algSpec _).obj (op L)).hom ≫ f₀.left
  exact (Category.assoc _ _ _).trans ((whisker_eq _ hsnd).trans
    (normal_tensor_projection_assoc a₀ L f₀.left))

include hfN in
/-- The square making the map `normalG` a map over the curve. -/
theorem normalG_w :
    (Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
        Local.cameralNormalizationMap (Local.extendArc a₀)) ≫
      DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve =
    ((Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
        fN ≫ ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom) ≫ a.left) ≫
      (E.twistedBase D).hom := by
  have e2 : d.map ≫ a.left ≫ (E.twistedBase D).hom = d.toCurve := by
    rw [Over.w a]
  simp only [Category.assoc]
  exact whisker_eq _ ((normalization_projection_assoc a₀ d.toCurve).trans
    ((whisker_eq _ e2.symm).trans
      ((reassoc_of% hfN) (a.left ≫ (E.twistedBase D).hom)).symm))

/-- The map from the normal test to the cameral cover of the disc, through the
normalization map. -/
def normalG : (Over.map (E.twistedBase D).hom).obj
      ((Over.map a.left).obj (TorusEvaluation.normalTest ν fN L)) ⟶
    Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) :=
  Over.homMk (Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
    Local.cameralNormalizationMap (Local.extendArc a₀)) (normalG_w E D d a₀ ν fN hfN L)

theorem normalG_proj :
    normalG E D d a₀ ν fN hfN L ≫
        Over.homMk (U := Over.mk (DeltaCodimension.DiscCover.discProjection
          (Local.extendArc a₀) ≫ d.toCurve)) (V := Over.mk d.toCurve)
        (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl =
      (Over.map (E.twistedBase D).hom).map
        ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L)) ≫
        proj E D a d L := by
  apply Over.OverMorphism.ext
  change (Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
      Local.cameralNormalizationMap (Local.extendArc a₀)) ≫
      DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) =
    Spec.map (rightInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
      ((algSpec _).obj (op L)).hom
  exact (Category.assoc _ _ _).trans (normal_tensor_projection a₀ L)

theorem normalG_toral
    (y : Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) ⟶
      E.twistedSpace D)
    (hfst : fN ≫ ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
        cameralLift X (E.twistedCover D) a =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫ y.left) :
    (TorusEvaluation.normalFrame ν fN L).toralPoint = normalG E D d a₀ ν fN hfN L ≫ y := by
  apply Over.OverMorphism.ext
  change (Spec.map _ ≫ fN) ≫ ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
      cameralLift X (E.twistedCover D) a =
    (Spec.map _ ≫ Local.cameralNormalizationMap (Local.extendArc a₀)) ≫ y.left
  exact (Category.assoc _ _ _).trans ((whisker_eq _ hfst).trans (Category.assoc _ _ _).symm)

/-- The ring map `b ↦ (1 ⊗ b) ⊗ 1` from the toral algebra to `B' ⊗ L`, through the
change of coefficients `k → K` and the normalization map, where `B'` is the
normalized cameral algebra. -/
abbrev normalToral : CommRingCat.of (toralAlgebra k M) ⟶
    CommRingCat.of (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L) :=
  letI := (Local.extendArc a₀).toRingHom.toAlgebra
  CommRingCat.ofHom (toralScalarMap k K M) ≫
    CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := toralInvariants K R)
      (A := PowerSeries K) (B := toralAlgebra K M)).toRingHom ≫
    CommRingCat.ofHom (Local.normalizationMap (Local.extendArc a₀)).toRingHom ≫
    leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))

set_option synthInstance.maxHeartbeats 400000 in
attribute [local instance] Algebra.TensorProduct.rightAlgebra in
/-- The joint evaluation of the cameral frame of the normal test, read in `Spec (B' ⊗ L)`,
is the change of coefficients of the cover followed by the normalization map. -/
theorem joint_normal (r : LineFrame D (Over.mk d.toCurve))
    (hp : Cameral.FixedChart.param s (chart E D a d r) = Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (y : Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) ⟶
      E.twistedSpace D)
    (hy : DeltaCodimension.DiscCover.spacePoint E r s
        (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y =
      DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀))
    (hfst : fN ≫ ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
        cameralLift X (E.twistedCover D) a =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫ y.left)
    (hsnd : fN ≫ ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
        pullback.fst P.hom (family X (Over.mk t)).hom =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ f₀.left)
    (w : Cameral.coverRing k R ((Cameral.parameterTest a₀.toRingHom).obj L)) :
    letI := a₀.toRingHom.toAlgebra
    (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom
      (Cameral.FixedChart.joint (Cameral.AffineChart.sectionAt s L)
        (discTest E D a d r L ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L)))
        (discFrame E D a d r sP L
          ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L))
          (TorusEvaluation.normalFrame ν fN L))
        (discFrame_s E D a d r s sP f₀ L
          ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L))
          (TorusEvaluation.normalFrame ν fN L) (normalFrame_w E D d f₀ a₀ ν fN hfN L hsnd) hsf)
        (((AffineWeil.tensorFunctor (toralInvariants k R) (toralAlgebra k M)).map
          (Cameral.AffineChart.testIso (.id ρ) s (chart E D a d r) a₀.toRingHom L hp).inv).hom w)) =
      Algebra.TensorProduct.map (Local.normalizationMap (Local.extendArc a₀))
        (AlgHom.id (PowerSeries K) L)
        (Algebra.TensorProduct.map (Local.discCoverMap a₀) (AlgHom.id (PowerSeries K) L)
          ((AffineWeil.BaseChange.tensorEquiv (toralInvariants k R) (toralAlgebra k M)
            (PowerSeries K) L).symm w)) := by
  let _ := a₀.toRingHom.toAlgebra
  let _ := (Local.extendArc a₀).toRingHom.toAlgebra
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | tmul b t' =>
    let G := normalG E D d a₀ ν fN hfN L
    have hj := joint_discFrame_tmul E D a d r s a₀ sP f₀ hp L
      ((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L))
      (TorusEvaluation.normalFrame ν fN L) (normalFrame_w E D d f₀ a₀ ν fN hfN L hsnd) hsf
      (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y G
      (normalG_proj E D d a₀ ν fN hfN L) (normalG_toral E D d a₀ ν fN hfN L y hfst) b t'
    refine (congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of
      (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom z) hj).trans ?_
    have hg : G.left ≫ DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀) =
        Spec.map (normalToral a₀ L) := by
      change (Spec.map (leftInclusion L (Local.normalizedCameral (Local.extendArc a₀))) ≫
          Spec.map (CommRingCat.ofHom _)) ≫
        (Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _)) = _
      rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (Category.assoc _ _ _)
    have f1 : (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom
          (G.left.appTop.hom (Cameral.FixedChart.coord
            (DeltaCodimension.DiscCover.spacePoint E r s
              (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y)
            b)) = (normalToral a₀ L).hom b := by
      refine (congrArg (fun X' => (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom
          (G.left.appTop.hom (Cameral.FixedChart.coord X' b))) hy).trans ?_
      refine (congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom z)
          (DFunLike.congr_fun (Cameral.FixedChart.coord_pre
            (DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀)) G.left) b).symm).trans ?_
      refine (congrArg (fun X' => (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom
          (Cameral.FixedChart.coord X' b)) hg).trans ?_
      exact DFunLike.congr_fun (Langlands.Ngo.Cameral.AffineChart.spec_coord (normalToral a₀ L).hom) b
    have f2 : (Scheme.ΓSpecIso (CommRingCat.of
        (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom
          (((Over.map a.left).map (TorusEvaluation.normalPoint ν d.map fN hfN L)).left.appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of L)).inv.hom t')) =
        (1 : Local.normalizedCameral (Local.extendArc a₀)) ⊗ₜ[PowerSeries K] (t' : L) :=
      DFunLike.congr_fun (Langlands.Ngo.Cameral.AffineChart.spec_coord
        (rightInclusion L (Local.normalizedCameral (Local.extendArc a₀))).hom) t'
    have he : (AffineWeil.BaseChange.tensorEquiv (toralInvariants k R) (toralAlgebra k M)
        (PowerSeries K) L).symm
          (b ⊗ₜ[toralInvariants k R] t' :
            Cameral.coverRing k R ((Cameral.parameterTest a₀.toRingHom).obj L)) =
        ((1 : PowerSeries K) ⊗ₜ[toralInvariants k R] b) ⊗ₜ[PowerSeries K] (t' : L) := by
      rw [AlgEquiv.symm_apply_eq, AffineWeil.BaseChange.tensorEquiv_tmul, map_one, one_mul]
    have hc : Local.discCoverMap a₀ ((1 : PowerSeries K) ⊗ₜ[toralInvariants k R] b) =
        (1 : PowerSeries K) ⊗ₜ[toralInvariants K R] toralScalarMap k K M b := by
      change (1 : PowerSeries K) • ((1 : PowerSeries K) ⊗ₜ[toralInvariants K R]
        toralScalarMap k K M b) = _
      rw [one_smul]
    have key : Algebra.TensorProduct.map (Local.normalizationMap (Local.extendArc a₀))
          (AlgHom.id (PowerSeries K) L)
          (Algebra.TensorProduct.map (Local.discCoverMap a₀) (AlgHom.id (PowerSeries K) L)
            (((1 : PowerSeries K) ⊗ₜ[toralInvariants k R] b) ⊗ₜ[PowerSeries K] (t' : L))) =
        Local.normalizationMap (Local.extendArc a₀)
          ((1 : PowerSeries K) ⊗ₜ[toralInvariants K R] toralScalarMap k K M b) ⊗ₜ[PowerSeries K]
            (t' : L) :=
      (congrArg (Algebra.TensorProduct.map (Local.normalizationMap (Local.extendArc a₀))
          (AlgHom.id (PowerSeries K) L))
        (Algebra.TensorProduct.map_tmul (Local.discCoverMap a₀) (AlgHom.id (PowerSeries K) L)
          ((1 : PowerSeries K) ⊗ₜ[toralInvariants k R] b) (t' : L))).trans
      ((Algebra.TensorProduct.map_tmul (Local.normalizationMap (Local.extendArc a₀))
          (AlgHom.id (PowerSeries K) L)
          (Local.discCoverMap a₀ ((1 : PowerSeries K) ⊗ₜ[toralInvariants k R] b)) (t' : L)).trans
        (congrArg (fun z => Local.normalizationMap (Local.extendArc a₀) z ⊗ₜ[PowerSeries K]
          (t' : L)) hc))
    refine (RingHom.map_mul _ _ _).trans ((congrArg₂ (· * ·) f1 f2).trans ?_)
    refine Eq.trans ?_ ((congrArg (fun z => Algebra.TensorProduct.map
      (Local.normalizationMap (Local.extendArc a₀)) (AlgHom.id (PowerSeries K) L)
        (Algebra.TensorProduct.map (Local.discCoverMap a₀) (AlgHom.id (PowerSeries K) L) z))
          he).trans key).symm
    change (Local.normalizationMap (Local.extendArc a₀) ((1 : PowerSeries K) ⊗ₜ[toralInvariants K R]
        toralScalarMap k K M b) ⊗ₜ[PowerSeries K] (1 : L)) *
      ((1 : Local.normalizedCameral (Local.extendArc a₀)) ⊗ₜ[PowerSeries K] (t' : L)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end DiscChart

namespace AdaptedFrames

variable (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
  (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op sP) (W : Tw.Weyl)

include hsf in
/-- On a formal disc inside `W i`, restricted along a map `fN` from the normalized
cameral cover of the disc, the cover character of a point of the glued evaluation is
the comparison of the disc centralizer with the fixed Weil group of the cameral
algebra, followed by the normalization map. -/
theorem coverValue_disc [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N]
    [Module.Finite ℤ N] [R.IsReduced] {b : R.Base} (hg : GoodCharacteristic k b)
    [IsAffineHom (ν ≫ (splitCameralCover X P (E.twistedCover D) a).hom)]
    (i : Fr.index) (hdi : Set.range d.map ⊆ Fr.W i)
    (hp : Cameral.FixedChart.param s (DiscChart.chart E D a d (discLineFrame E D d Fr i hdi)) =
      Spec.map (CommRingCat.ofHom a₀.toRingHom))
    (hr : u.IsRoot)
    (y : Over.mk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ d.toCurve) ⟶
      E.twistedSpace D)
    (hy : DeltaCodimension.DiscCover.spacePoint E (discLineFrame E D d Fr i hdi) s
        (Over.homMk (DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀)) rfl) y =
      DeltaCodimension.DiscCover.splitLift k (Local.extendArc a₀))
    (hfst : fN ≫ ν ≫ splitCameralFst X P (E.twistedCover D) a ≫
        cameralLift X (E.twistedCover D) a =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫ y.left)
    (hsnd : fN ≫ ν ≫ splitCameralSnd X P (E.twistedCover D) a ≫
        pullback.fst P.hom (family X (Over.mk t)).hom =
      Local.cameralNormalizationMap (Local.extendArc a₀) ≫
        DeltaCodimension.DiscCover.discProjection (Local.extendArc a₀) ≫ f₀.left)
    (x : affinePoints (DiscChart.discGroup E D h a d).toGrp L) (χ : M) :
    Algebra.TensorProduct.map (coverRestrict _ d.map fN hfN) (AlgHom.id (PowerSeries K) L)
        (tensorSections (isPullback_cover _ d.map) L
          ((Fr.evaluation sP E D u h he hd ht hs W).coverValue ν (algebraTest d.map L)
            (baseChangePointsEquiv d.map (centralizer X (h.commGroup Ld Qd) a).toGrp _ x)
            (.ofAdd χ)).val) =
      Algebra.TensorProduct.map (Local.normalizationMap (Local.extendArc a₀))
        (AlgHom.id (PowerSeries K) L)
        (((DiscChart.comparison E D h a d (discLineFrame E D d Fr i hdi) s a₀ hg hp hr).app
          L x).1 (.ofAdd χ)).val := by
  refine (TorusEvaluation.coverValue_normal (Fr.evaluation sP E D u h he hd ht hs W) ν d.map fN
    hfN L _ (.ofAdd χ)).trans ?_
  refine (congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of
      (Local.normalizedCameral (Local.extendArc a₀) ⊗[PowerSeries K] L))).hom (Units.val z))
    (evaluation_disc E D h d sP f₀ s hsf u Fr a₀ he hd ht hs W i hdi hp hr L x
      (TorusEvaluation.normalPoint ν d.map fN hfN L) (TorusEvaluation.normalFrame ν fN L)
      (DiscChart.normalFrame_w E D d f₀ a₀ ν fN hfN L hsnd) χ)).trans ?_
  exact DiscChart.joint_normal E D d sP f₀ s hsf a₀ ν fN hfN L (discLineFrame E D d Fr i hdi) hp
    y hy hfst hsnd
    (((DiscChart.rootComparison E D h a d (discLineFrame E D d Fr i hdi) s a₀ hp hr).app
      L x).val (.ofAdd χ)).val

end AdaptedFrames

end Disc

end Langlands.Ngo.Hitchin
