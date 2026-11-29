import Langlands.Correspondence.Laumon.FourierRealization
import WeilConjectures.CategoryTheory.Adjunction.ProjectionMorphismDualizable
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Closed.Braided
import WeilConjectures.PoincareDuality.Biduality.Constructible
import WeilConjectures.PoincareDuality.Poincare
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.AffineLineConstant
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.AffineLineUnitLocal
import WeilConjectures.SmoothPurity.TateTwistDualizable
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.TraceFormula.Dualizing
import WeilConjectures.WeilSheaf.CondensedModelDescent

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Finite k]
  (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

private theorem isIso_affineLineUliftUnit :
    IsIso ((derivedUpperStarLowerStarAdjunction 𝐐[ℓ]
      (𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k))).unit.app (𝟙_ _)) := by
  let q : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : Algebra.IndEtale k (AlgebraicClosure k) :=
    Algebra.IndEtale.of_isSeparable k (AlgebraicClosure k)
  have : WeaklyEtale q := by
    change WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    infer_instance
  have : QuasiCompact q := by
    change QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
    infer_instance
  have : Surjective q := ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  let cover : Scheme.Cover.{u} Scheme.proetalePrecoverage (Spec (.of k)) :=
    Precoverage.ZeroHypercover.singleton q
      (Scheme.Hom.singleton_mem_propQCPrecoverage (P := @WeaklyEtale) inferInstance)
  have hℓ : IsUnit (ℓ : k) :=
    isUnit_iff_ne_zero.mpr (neZero_natCast_of_ringChar_ne ℓ (k := k)).out
  refine isIso_affineLineUnit_app_of_cover 𝐐[ℓ] cover (𝟙_ _) fun i ↦ ?_
  change IsIso ((derivedUpperStarLowerStarAdjunction 𝐐[ℓ]
    (𝔸(ULift.{u} (Fin 1); Spec (.of (AlgebraicClosure k))) ↘
      Spec (.of (AlgebraicClosure k)))).unit.app ((L((q)^*⟦𝐐[ℓ]⟧)).obj (𝟙_ _)))
  let S := Spec (.of (AlgebraicClosure k))
  let adj := derivedUpperStarLowerStarAdjunction 𝐐[ℓ] (𝔸(ULift.{u} (Fin 1); S) ↘ S)
  exact (NatTrans.isIso_app_iff_of_iso adj.unit (leftDerivedUpperStarUnitIso 𝐐[ℓ] q)).2
    (isIso_affineLineUnit_app_tensorUnit_padicAlgCl ℓ (𝟙 S)
      (by simpa using hℓ.map (algebraMap k (AlgebraicClosure k))))

/-- The adjunction unit at the arithmetic constant complex is invertible for the
structure morphism of the affine line. -/
theorem isIso_arithmeticAffineLineUnit :
    IsIso ((derivedUpperStarLowerStarAdjunction 𝐐[ℓ]
      (affineLine k ↘ Spec (.of k))).unit.app (𝟙_ _)) := by
  let S := Spec (.of k)
  let p := 𝔸(ULift.{u} (Fin 1); S) ↘ S
  let p' := affineLine k ↘ S
  let e := AffineSpace.reindexIso S (Equiv.ofUnique (ULift.{u} (Fin 1)) PUnit.{u + 1})
  have sq : IsPullback e.hom p' p (𝟙 S) := by
    apply IsPullback.of_horiz_isIso
    exact ⟨(AffineSpace.reindex_over _ S).trans (Category.comp_id _).symm⟩
  have h := isIso_baseChangeMap_of_weaklyEtale 𝐐[ℓ] sq
  rw [CondensedRing.baseChangeMap] at h
  have := isIso_affineLineUliftUnit k ℓ
  have hUnit := (Adjunction.isIso_map_unit_app_iff_of_isIso_exchangeRight_app
    (derivedUpperStarLowerStarAdjunction 𝐐[ℓ] p)
    (derivedUpperStarLowerStarAdjunction 𝐐[ℓ] p')
    (pullbackSquareComparison 𝐐[ℓ] sq.toCommSq) (𝟙_ _)).1 inferInstance
  exact (NatTrans.isIso_app_iff_of_iso _
    (leftDerivedUpperStarUnitIso 𝐐[ℓ] (𝟙 S))).1 hUnit

/-- Ordinary pushforward of the constant complex on the arithmetic affine line. -/
def arithmeticAffineLineLowerStarUnitIso :
    (boundedConstructibleLowerStar ℓ (fourierLineStructure k)).obj (𝟙_ _) ≅ 𝟙_ _ := by
  let p := fourierLineStructure k
  let R := R((p.left)_*⟦𝐐[ℓ]⟧)
  haveI : IsIso ((derivedUpperStarLowerStarAdjunction 𝐐[ℓ] p.left).unit.app (𝟙_ _)) :=
    isIso_arithmeticAffineLineUnit k ℓ
  refine (ObjectProperty.fullyFaithfulι _).preimageIso ?_
  exact (boundedConstructibleLowerStarCompatibility ℓ p).app _ ≪≫
    R.mapIso (leftDerivedUpperStarUnitIso 𝐐[ℓ] p.left).symm ≪≫
    (asIso ((derivedUpperStarLowerStarAdjunction 𝐐[ℓ] p.left).unit.app (𝟙_ _))).symm

attribute [local instance] boundedConstructibleBraiding

/-- Ordinary pushforward of any shifted Tate twist on the arithmetic affine line. -/
def arithmeticAffineLineLowerStarTateIso (d n : ℤ) :
    (boundedConstructibleLowerStar ℓ (fourierLineStructure k)).obj
      (boundedConstructibleTateTwist ℓ (fourierLine k) d n) ≅
    boundedConstructibleTateTwist ℓ (fourierBase k) d n := by
  let p := fourierLineStructure k
  let T := boundedConstructibleTateTwist ℓ (fourierBase k) d n
  let adj := boundedConstructibleUpperStarLowerStarAdjunction ℓ p
  let E : Dᵇc((fourierLine k).left)⟦𝐐[ℓ]⟧ := 𝟙_ _
  have := adj.isIso_projectionMorphism_of_isDualizable
    (isDualizable_boundedConstructibleTateTwist_shift ℓ (X := fourierBase k) d n) E
  let e := boundedConstructibleUpperStarTateTwistIso ℓ p d n
  exact (boundedConstructibleLowerStar ℓ p).mapIso (e.symm ≪≫ (λ_ _).symm) ≪≫
    (asIso (adj.projectionMorphism E T)).symm ≪≫
    (tensorRight T).mapIso (arithmeticAffineLineLowerStarUnitIso k ℓ) ≪≫
    (λ_ T)

set_option backward.isDefEq.respectTransparency false in
private def tateTwistOneTensorNegIso {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    tateTwist X ℓ 1 ⊗ tateTwist X ℓ (-1) ≅ 𝟙_ _ := by
  let q := pullback.fst f (Scheme.specSepClosureHom k)
  let L := tateTwist X ℓ 1
  haveI : WeaklyEtale q := by dsimp [q]; infer_instance
  let G := (ProEtale.upperStar Ab.{u + 1} q).mapMod (condensedRingObj 𝐐[ℓ] X)
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  haveI : NeZero (ℓ : SeparableClosure k) :=
    ‹NeZero (ℓ : k)›.of_injective (algebraMap k (SeparableClosure k)).injective
  let h := IsSepClosed.exists_isPrimitiveRoot_pow_eq (SeparableClosure k) ℓ
  let ζ := Classical.choose h
  have hζ : ∀ m : ℕ, IsPrimitiveRoot (ζ m) (ℓ ^ m) := (Classical.choose_spec h).1
  have hζ' : ∀ m : ℕ, ζ (m + 1) ^ ℓ = ζ m := (Classical.choose_spec h).2
  let e₁ := upperStarMapModExtendScalarsIsoUnit q
    (Profinite.padicIntRingObjToPadicAlgCl ℓ) _
    (upperStarMapModTateModuleIsoUnit q (pullback.snd f (Scheme.specSepClosureHom k)) ℓ hζ hζ')
  let e : G.obj L ≅ 𝟙_ _ := upperStarMapModTateTwistIsoUnit q ℓ e₁ 1
  have hG {A B : Mod _ (condensedRingObj 𝐐[ℓ] X)} (g : A ⟶ B) (hg : IsIso (G.map g)) :
      IsIso g := by
    let cover := Scheme.sepClosureCover f
    have (i : cover.I₀) : WeaklyEtale (cover.f i) :=
      Scheme.proetalePrecoverage_le_precoverage_weaklyEtale _ cover.mem₀ (.mk i)
    suffices IsIso ((Mod.forget _).map g) from isIso_of_reflects_iso g (Mod.forget _)
    refine ProEtale.isIso_of_isIso_localizationRestriction Ab.{u + 1} g.hom
      cover.f cover.mem₀ fun i ↦ ?_
    have hg' : IsIso ((ProEtale.upperStar Ab.{u + 1} q).map g.hom) :=
      (Mod.forget _).map_isIso (G.map g)
    exact (NatIso.isIso_map_iff
      (ProEtale.upperStarIsoLocalizationRestriction Ab.{u + 1} q inferInstance) g.hom).1 hg'
  letI : IsCommMonObj ((ProEtale.upperStar Ab.{u + 1} q).obj
      (condensedRingObj 𝐐[ℓ] X)) :=
    Functor.isCommMonObj_obj (F := ProEtale.upperStar Ab.{u + 1} q)
  have hL : IsInvertible (G.obj L) := (isInvertible_iff_of_braided _).2
    ⟨𝟙_ _, ⟨(e ⊗ᵢ Iso.refl _) ≪≫ (λ_ _)⟩⟩
  letI := isIso_ihomComparison_upperStar Ab.{u + 1} q
  have hL' := isInvertible_of_isIso_ihomComparison G hG hL
  exact @asIso _ _ _ _ ((ihom.ev L).app (𝟙_ _)) (hL'.isIso_ev (𝟙_ _))

/-- The shifted twists `E(1)[n]` and `E(-1)[-n]` are tensor inverses. -/
def boundedConstructibleTateTwistOneTensorNegIso (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℤ) :
    boundedConstructibleTateTwist ℓ X 1 n ⊗ boundedConstructibleTateTwist ℓ X (-1) (-n) ≅
      𝟙_ _ := by
  let A := tateTwistDerived X.left ℓ 1
  let B := tateTwistDerived X.left ℓ (-1)
  haveI : NeZero (ℓ : k) := neZero_natCast_of_ringChar_ne ℓ
  let e : A ⊗ B ≅ 𝟙_ _ :=
    (isLocallyFree_tateTwist ℓ X.hom 1).singleFunctorTensorObjIso _ 0 ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (tateTwistOneTensorNegIso k ℓ X.hom) ≪≫
      DerivedCategory.singleFunctorObjUnitIso _
  refine (ObjectProperty.fullyFaithfulι _).preimageIso ?_
  exact DerivedCategory.shiftTensorShiftIso _ A B n (-n) ≪≫
    (shiftFunctor _ (n + -n)).mapIso e ≪≫ (shiftFunctorZero' _ _ (add_neg_cancel n)).app _

set_option backward.isDefEq.respectTransparency false in
/-- Compact cohomology of the constant complex on the arithmetic affine line. -/
def arithmeticAffineLineLowerShriekUnitIso :
    (boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj (𝟙_ _) ≅
      boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2) := by
  let p := fourierLineStructure k
  let K := (boundedConstructibleLowerShriek ℓ p).obj (𝟙_ _)
  let T := boundedConstructibleTateTwist ℓ (fourierBase k) 1 2
  let T' := boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2)
  haveI : SmoothOfRelativeDimension 1 p.left := by
    change SmoothOfRelativeDimension 1 (affineLine k ↘ Spec (.of k))
    simpa [affineLine] using
      AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k))
  haveI := isIso_poincareMap ℓ p 1
  haveI := isIso_verdierBiduality ℓ (X := fourierBase k) K
  let H := boundedConstructibleHom ℓ (fourierBase k)
  let eω : dualizingComplex ℓ (fourierBase k) ≅ 𝟙_ _ :=
    dualizingComplexPointIso ℓ k
  let e : verdierDual ℓ (X := fourierBase k) K ≅ T :=
    (H.obj (op K)).mapIso eω ≪≫
      (asIso (poincareMap ℓ p 1)).symm ≪≫ arithmeticAffineLineLowerStarTateIso k ℓ 1 2
  let eT := boundedConstructibleTateTwistOneTensorNegIso k ℓ (fourierBase k) 2
  letI : ExactPairing T' T := exactPairingOfTensorIso ((β_ T' T) ≪≫ eT) eT
  exact asIso (verdierBiduality ℓ (X := fourierBase k) K) ≪≫
    (H.mapIso e.symm.op).app _ ≪≫ (H.obj (op T)).mapIso eω ≪≫
    ihomObjUnitIso T' T

end Langlands.Henniart.Laumon
