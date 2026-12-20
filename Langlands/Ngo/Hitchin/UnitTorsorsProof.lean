import Langlands.Ngo.Hitchin.UnitTorsors
import Langlands.GroupScheme.TorsorPresheafComparison
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorExtension
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.GroupScheme.IntegralTorsorPoint
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeWeilRestrictionComparison
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSmooth
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionSurjective
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Restricting multiplicative torsors along finite locally free morphisms -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.AlgebraicGeometry.AlgebraicSpace Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin
namespace UnitRestriction

section Models

open CategoryTheory.Limits

/-- The affine Weil restriction of a smooth affine surjection is surjective.
Over an algebraically closed field one can first choose a point on each
reduced component of the finite fibre and then lift through its nilradical. -/
private theorem surjective_affine (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B] (V : Over (Spec (CommRingCat.of B)))
    [IsAffine V.left] [Smooth V.hom] [Surjective V.hom] :
    Surjective (affineWeilRestriction A B V).hom := by
  classical
  constructor
  intro t
  obtain ⟨K, _, _, _, ht⟩ := exists_isAlgClosed_point A t
  let D := B ⊗[A] K
  have : IsArtinianRing (K ⊗[A] B) := isArtinian_of_tower K inferInstance
  have : IsArtinianRing D := (Algebra.TensorProduct.comm A K B).toRingEquiv.isArtinianRing
  let N := nilradical D
  let (I : MaximalSpectrum (D ⧸ N)) : Field ((D ⧸ N) ⧸ I.asIdeal) :=
    Ideal.Quotient.field I.asIdeal
  have hclosed : ∀ I : MaximalSpectrum (D ⧸ N), IsAlgClosed ((D ⧸ N) ⧸ I.asIdeal) := by
    intro I
    let φ : K →+* (D ⧸ N) ⧸ I.asIdeal :=
      (Ideal.Quotient.mk I.asIdeal).comp ((Ideal.Quotient.mk N).comp
        ((Algebra.TensorProduct.comm A K B).toRingEquiv.toRingHom.comp
          (algebraMap K (K ⊗[A] B))))
    have hφ : φ.IsIntegral := by
      refine RingHom.IsIntegral.trans _ (Ideal.Quotient.mk I.asIdeal)
        (RingHom.IsIntegral.trans _ (Ideal.Quotient.mk N)
          (RingHom.IsIntegral.trans (algebraMap K (K ⊗[A] B))
            (Algebra.TensorProduct.comm A K B).toRingEquiv.toRingHom ?_ ?_) ?_) ?_
      · exact Algebra.IsIntegral.isIntegral
      · exact RingHom.isIntegral_of_surjective _
          (Algebra.TensorProduct.comm A K B).toRingEquiv.surjective
      · exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
      · exact RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective
    exact IsAlgClosed.of_ringEquiv K _
      (RingEquiv.ofBijective φ (IsAlgClosed.ringHom_bijective_of_isIntegral φ hφ))
  have := affineCoordinate_smooth B V
  have hpts : ∀ I : MaximalSpectrum (D ⧸ N),
      Nonempty (AffineCoordinateRing B V →ₐ[B] (D ⧸ N) ⧸ I.asIdeal) := by
    intro I
    have := hclosed I
    obtain ⟨y, hy⟩ := V.hom.surjective
      (Spec.algebraMap B ((D ⧸ N) ⧸ I.asIdeal) (IsLocalRing.closedPoint _))
    obtain ⟨q⟩ := nonempty_ringPoint_of_isAlgClosed B V _ y hy
    exact ⟨affineSchemePointEquiv B V _ q⟩
  obtain ⟨f⟩ := Langlands.Algebra.nonempty_algHom_of_isArtinianRing hpts
  let q : RingPoint B V D := (affineSchemePointEquiv B V D).symm f
  let r : RingPoint A (affineWeilRestriction A B V) K :=
    (affineWeilRestrictionPointEquiv A B V K).symm q
  refine ⟨r.left (IsLocalRing.closedPoint K), ?_⟩
  rw [← Scheme.Hom.comp_apply, Over.w r]
  exact ht

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

private abbrev restricted (V : Over X) : (Over Y)ᵒᵖ ⥤ Type (u + 1) :=
  (Over.pullback p).op ⋙ (schemeYoneda X).obj V

/-- On an affine test the base change of `p` is the spectrum of a finite
projective algebra. -/
private theorem chart (A : Type u) [CommRing A] (j : Spec (CommRingCat.of A) ⟶ Y) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : Module.Finite A B)
      (_ : Module.Projective A B) (i : Spec (CommRingCat.of B) ⟶ X),
      IsPullback i (Spec.algebraMap A B) p j := by
  let U := Limits.pullback p j
  have : IsAffine U := isAffine_of_isAffineHom (Limits.pullback.snd p j)
  let B := Γ(U, ⊤)
  let φ := Spec.preimage (U.isoSpec.inv ≫ Limits.pullback.snd p j)
  let : Algebra A B := φ.hom.toAlgebra
  have hφ : Spec.map φ = U.isoSpec.inv ≫ Limits.pullback.snd p j := Spec.map_preimage _
  have : Module.Finite A B := (IsFinite.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  have : Module.Flat A B := Flat.SpecMap_iff.mp (by rw [hφ]; infer_instance : Flat (Spec.map φ))
  have : Algebra.FinitePresentation A B :=
    (LocallyOfFinitePresentation.SpecMap_iff φ).mp (by rw [hφ]; infer_instance)
  have : Module.FinitePresentation A B := Module.FinitePresentation.of_finite_of_finitePresentation _ _
  refine ⟨B, inferInstance, inferInstance, inferInstance, Module.Flat.projective_of_finitePresentation,
    U.isoSpec.inv ≫ Limits.pullback.fst p j, ?_⟩
  change IsPullback _ (Spec.map φ) p j
  rw [hφ]
  exact IsPullback.of_iso_pullback ⟨by rw [Category.assoc, Limits.pullback.condition, Category.assoc]⟩
    U.isoSpec.symm rfl rfl

private theorem localModel (V : Over X) [IsAffineHom V.hom] [Smooth V.hom] [Surjective V.hom]
    (A : Type u) [CommRing A] (j : Spec (CommRingCat.of A) ⟶ Y) :
    Nonempty (PresheafTorsor.SmoothAffineModel ((Over.map j).op ⋙ restricted p V)) := by
  obtain ⟨B, _, _, _, _, i, hi⟩ := chart p A j
  let W := (Over.pullback i).obj V
  have : IsAffineHom W.hom := MorphismProperty.pullback_snd _ _ ‹IsAffineHom V.hom›
  have : IsAffine W.left := isAffine_of_isAffineHom W.hom
  have : Smooth W.hom := MorphismProperty.pullback_snd _ _ ‹Smooth V.hom›
  have : Surjective W.hom := MorphismProperty.pullback_snd _ _ ‹Surjective V.hom›
  let R := affineWeilRestriction A B W
  let e : (schemeYoneda _).obj R ≅ (Over.map j).op ⋙ restricted p V :=
    affineWeilRestrictionPresheafIso A B W ≪≫
      Functor.isoWhiskerLeft (Over.pullback (Spec.algebraMap A B)).op
        (schemeYonedaBaseChangeIso i V) ≪≫
      (weilRestrictionBaseChangePresheafIso hi ((schemeYoneda _).obj V)).symm
  refine ⟨⟨R, (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm e,
    ?_, inferInstance, surjective_affine A B W⟩⟩
  infer_instance

private def model (P : GmTorsor X) : PresheafTorsor.SmoothAffineModel (restricted p P.X) := by
  have : IsAffineHom (Gm X).toGrp.X.hom := isAffineHom_gm X
  have : Smooth (Gm X).toGrp.X.hom := smooth_gm X
  have := P.affine
  have : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul (Gm X).toGrp P.X
    P.flat P.surjective inferInstance P.isIso_leftSMul
  have hs : Presheaf.IsSheaf (fppfTopology Y) (restricted p P.X) :=
    ((weilRestriction p).obj ((schemeSheaf X).obj P.X)).property
  let U := Y.affineOpenCover
  exact PresheafTorsor.SmoothAffineModel.zariskiGlue
    (hs.of_le (by
      intro T R hR
      rw [GrothendieckTopology.mem_over_iff] at hR ⊢
      exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _ hR))
    U.openCover (fun i => (localModel p P.X (U.X i) (U.f i)).some)

end Models

variable {X Y : Scheme.{u}} {p : X ⟶ Y} {J : CommGroupScheme Y} (E : UnitRestriction p J)

/-- Transfer the simply transitive action through the specified isomorphism of units. -/
private def act (P : GmTorsor X) : PresheafTorsor.Action J.toGrp (restricted p P.X) where
  act {T} g x := P.pointsAction.act (E.gmPoints T g) x
  one_act {T} x := by rw [map_one, P.pointsAction.one_act]
  mul_act {T} g h x := by rw [map_mul, P.pointsAction.mul_act]
  naturality {T T'} a g x := by
    rw [E.gmPoints_naturality]
    exact P.pointsAction.naturality ((Over.pullback p).map a) (E.gmPoints T g) x
  simplyTransitive {T} x y := by
    obtain ⟨g, hg, hu⟩ := P.pointsAction.simplyTransitive (Z := (Over.pullback p).obj T) x y
    refine ⟨(E.gmPoints T).symm g, ?_, ?_⟩
    · dsimp only
      rw [MulEquiv.apply_symm_apply]
      exact hg
    · intro k hk
      apply (E.gmPoints T).injective
      rw [MulEquiv.apply_symm_apply]
      exact hu _ hk

section Functor
variable [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

private def obj (P : GmTorsor X) : FppfTorsor J.toGrp :=
  (model p P).torsor (E.act P)

private def pts (P : GmTorsor X) (T : Over Y) :
    (T ⟶ (E.obj P).X) ≃ ((Over.pullback p).obj T ⟶ P.X) :=
  (model p P).represents.homEquiv.trans Equiv.ulift

private lemma pts_natural (P : GmTorsor X) {T T' : Over Y} (a : T' ⟶ T)
    (x : T ⟶ (E.obj P).X) :
    E.pts P T' (a ≫ x) = (Over.pullback p).map a ≫ E.pts P T x :=
  congrArg ULift.down ((model p P).represents.homEquiv_comp a x)

private lemma pts_smul (P : GmTorsor X) {T : Over Y} (g : T ⟶ J.X)
    (x : T ⟶ (E.obj P).X) :
    E.pts P T (g • x) = E.gmPoints T g • E.pts P T x :=
  congrArg ULift.down ((E.act P).representedAction_equivariant (model p P).represents g x)

variable {P Q R : GmTorsor X}

private def onHom (f : P ⟶ Q) : (E.obj P).X ⟶ (E.obj Q).X :=
  (E.pts Q _).symm (E.pts P _ (𝟙 _) ≫ f.iso.hom)

private lemma pts_onHom (f : P ⟶ Q) {T : Over Y} (x : T ⟶ (E.obj P).X) :
    E.pts Q T (x ≫ E.onHom f) = E.pts P T x ≫ f.iso.hom := by
  rw [E.pts_natural, onHom, Equiv.apply_symm_apply, ← Category.assoc, ← E.pts_natural,
    Category.comp_id]

private def map (f : P ⟶ Q) : E.obj P ⟶ E.obj Q :=
  EquivariantMap.toHom (P := E.obj P) (Q := E.obj Q) ⟨E.onHom f, by
    intro T g x
    apply (E.pts Q T).injective
    rw [E.pts_onHom, E.pts_smul, f.equivariant, E.pts_smul, E.pts_onHom]⟩

private def functor : GmTorsor X ⥤ FppfTorsor J.toGrp where
  obj := E.obj
  map := E.map
  map_id P := by
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    change E.onHom (𝟙 P) = 𝟙 _
    apply (E.pts P _).injective
    rw [onHom, Equiv.apply_symm_apply]
    exact Category.comp_id _
  map_comp {P Q R} f g := by
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    change E.onHom (f ≫ g) = E.onHom f ≫ E.onHom g
    apply (E.pts R _).injective
    rw [E.pts_onHom, onHom, onHom, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Category.assoc]
    rfl

end Functor

section Evaluation

open TwistBaseChange

/-- A point of a pulled back scheme factors through the unit of the slice adjunction. -/
private lemma factor {T : Over Y} {W : Over X} (x : W ⟶ (Over.pullback p).obj T) :
    (Over.mapPullbackAdj p).unit.app W ≫ (Over.pullback p).map (point p T W x) = x :=
  ((Over.mapPullbackAdj p).homEquiv W T).apply_symm_apply x

private lemma eval_unit {W : Over X} (h : W ⟶ ((GroupScheme.baseChange p).obj J.toGrp).X) :
    h ≫ E.gmPoints J.X (𝟙 _) = (Over.mapPullbackAdj p).unit.app W ≫
      E.gmPoints _ (baseChangePointsEquiv p J.toGrp W h) := by
  have e := E.gmPoints_naturality (baseChangePointsEquiv p J.toGrp W h) (𝟙 J.X)
  rw [Category.comp_id] at e
  rw [e, ← Category.assoc]
  exact congrArg (· ≫ E.gmPoints J.X (𝟙 _)) (factor (p := p) (T := J.X) h).symm

private def evalHom (W : Over X) :
    (W ⟶ ((GroupScheme.baseChange p).obj J.toGrp).X) →* (W ⟶ (Gm X).X) :=
  MonoidHom.mk' (fun h => h ≫ E.gmPoints J.X (𝟙 _)) (by
    intro h k
    rw [E.eval_unit, E.eval_unit, E.eval_unit, map_mul, map_mul, MonObj.comp_mul])

/-- Evaluate units on the cover at the diagonal section. -/
private def counit : (GroupScheme.baseChange p).obj J.toGrp ⟶ (Gm X).toGrp :=
  homOfPoints E.evalHom (by
    intro W W' a h
    exact Category.assoc a h (E.gmPoints J.X (𝟙 _)))

private lemma counit_hom : E.counit.hom.hom = E.gmPoints J.X (𝟙 _) := by
  rw [← Category.id_comp E.counit.hom.hom, counit, comp_homOfPoints]
  · exact Category.id_comp (E.gmPoints J.X (𝟙 _))
  · intro W W' a h
    exact Category.assoc a h (E.gmPoints J.X (𝟙 _))

private lemma counit_map {T : Over Y} (g : T ⟶ J.X) :
    (Over.pullback p).map g ≫ E.counit.hom.hom = E.gmPoints T g := by
  rw [E.counit_hom, ← E.gmPoints_naturality, Category.comp_id]

variable [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

private lemma eval_pt (P : GmTorsor X) {W : Over X} (z : W ⟶ ((E.obj P).pullback p).X) :
    z ≫ E.pts P _ (𝟙 _) = (Over.mapPullbackAdj p).unit.app W ≫
      E.pts P _ (point p (E.obj P).X W z) := by
  have e := E.pts_natural P (point p (E.obj P).X W z) (𝟙 _)
  rw [Category.comp_id] at e
  rw [e, ← Category.assoc, factor]

/-- The universal point exhibits the original torsor as extension of the
pullback of its restriction along the evaluation homomorphism. -/
private def evaluation (P : GmTorsor X) : Along E.counit ((E.obj P).pullback p) P where
  hom := E.pts P _ (𝟙 _)
  equivariant {W} h z := by
    have e : point p (E.obj P).X W (h • z) =
        baseChangePointsEquiv p J.toGrp W h • point p (E.obj P).X W z :=
      point_smul p J.toGrp (E.obj P).X h z
    rw [E.eval_pt, e, E.pts_smul, ModObj.comp_smul, E.counit_hom, E.eval_unit, E.eval_pt]

end Evaluation

section Equivalence

variable [IsFinite p] [Flat p] [LocallyOfFinitePresentation p]

/-- The universal point determines an equivariant arrow, since it gives a
section on the fppf cover obtained by pulling back the restriction. -/
private theorem faithful : E.functor.Faithful where
  map_injective {P Q} f g h := by
    have he : E.pts P _ (𝟙 _) ≫ f.iso.hom = E.pts P _ (𝟙 _) ≫ g.iso.hom := by
      have h' : E.onHom f = E.onHom g := congrArg (fun a => a.iso.hom) h
      exact (E.pts_onHom f (𝟙 _)).symm.trans
        ((congrArg (fun v => E.pts Q _ (𝟙 _ ≫ v)) h').trans (E.pts_onHom g (𝟙 _)))
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    let A := (E.obj P).pullback p
    have : EffectiveEpi (snd A.X P.X).left := by
      change EffectiveEpi (Limits.pullback.snd A.X.hom P.X.hom)
      infer_instance
    apply CocycleTorsor.hom_ext_of_effectiveEpi (snd A.X P.X)
    obtain ⟨k, hk, -⟩ := P.simplyTransitive (fst A.X P.X ≫ E.pts P _ (𝟙 _)) (snd A.X P.X)
    rw [← hk, f.equivariant, g.equivariant, Category.assoc, Category.assoc, he]

/-- Pull an arrow back and compare the two extensions along evaluation. -/
private theorem full : E.functor.Full where
  map_surjective {P Q} f := by
    have : Smooth (Gm X).toGrp.X.hom := smooth_gm X
    obtain ⟨g, hg⟩ := (E.evaluation P).compare (E.evaluation Q) (FppfTorsor.Hom.pullback f p)
    refine ⟨g, ?_⟩
    apply FppfTorsor.Hom.ext
    apply Iso.ext
    change E.onHom g = f.iso.hom
    apply (E.pts Q _).injective
    rw [onHom, Equiv.apply_symm_apply]
    change E.pts P _ (𝟙 _) ≫ g.iso.hom = (Over.pullback p).map f.iso.hom ≫ E.pts Q _ (𝟙 _) at hg
    rw [hg, ← E.pts_natural, Category.comp_id]
    rfl

omit [IsFinite p] [Flat p] [LocallyOfFinitePresentation p] in
private lemma pull_smul (A : FppfTorsor J.toGrp) {T : Over Y} (g : T ⟶ J.X) (x : T ⟶ A.X) :
    (Over.pullback p).map (g • x) =
      (show (Over.pullback p).obj T ⟶ ((GroupScheme.baseChange p).obj J.toGrp).X from
        (Over.pullback p).map g) •
      (show (Over.pullback p).obj T ⟶ (A.pullback p).X from (Over.pullback p).map x) := by
  let F := Over.pullback p
  change F.map (lift g x ≫ γ[J.X, A.X]) = lift (F.map g) (F.map x) ≫
    Functor.LaxMonoidal.μ F J.X A.X ≫ F.map γ[J.X, A.X]
  rw [F.map_comp, ← Category.assoc, Functor.Monoidal.lift_μ]

/-- A map from the pulled back torsor along the evaluation homomorphism
corresponds to an equivariant map into the restriction. -/
private def transpose {A : FppfTorsor J.toGrp} {P : GmTorsor X}
    (i : Along E.counit (A.pullback p) P) : A ⟶ E.obj P :=
  EquivariantMap.toHom (P := A) (Q := E.obj P) ⟨(E.pts P _).symm i.hom, by
    intro T g x
    apply (E.pts P T).injective
    rw [E.pts_smul, E.pts_natural, E.pts_natural, Equiv.apply_symm_apply, pull_smul,
      i.equivariant, E.counit_map]⟩

private theorem essSurj [IsAffineHom J.X.hom] : E.functor.EssSurj where
  mem_essImage A := by
    have : IsAffineHom ((GroupScheme.baseChange p).obj J.toGrp).X.hom :=
      MorphismProperty.pullback_snd _ _ ‹IsAffineHom J.X.hom›
    have : Smooth (Gm X).toGrp.X.hom := smooth_gm X
    have : IsAffineHom (Gm X).toGrp.X.hom := isAffineHom_gm X
    obtain ⟨P, ⟨i⟩⟩ := Along.exists_extension twistedTorsorStatement E.counit (A.pullback p)
    exact ⟨P, ⟨(asIso (E.transpose i)).symm⟩⟩

/-- Restriction with its pointwise comparison for the given identification of units. -/
private def comparison [IsAffineHom J.X.hom] : UnitTorsorEquivalence E := by
  have : E.functor.IsEquivalence := ⟨E.faithful, E.full, E.essSurj⟩
  exact ⟨E.functor.asEquivalence, E.pts, E.pts_natural, E.pts_smul, E.pts_onHom⟩

end Equivalence
end UnitRestriction

/-- Restricting multiplicative torsors along a finite locally free map gives
an equivalence with torsors for the specified group of units. -/
theorem unitTorsorStatement : UnitTorsorStatement.{u} := by
  intro X Y p _ _ _ J _ _ E
  exact ⟨E.comparison⟩

end Langlands.Ngo.Hitchin
