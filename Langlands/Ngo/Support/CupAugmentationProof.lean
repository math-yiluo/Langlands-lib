import Langlands.Ngo.Support.CupAugmentation
import Langlands.Ngo.Support.CupKunnethProof
import Langlands.Ngo.Support.CupScalarProof
import WeilConjectures.SixFunctors.ProEtale.Adic.TrivialRepresentation
import WeilConjectures.SixFunctors.ProEtale.Adic.UnitMatrix
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseLocallyFree
import WeilConjectures.Mathlib.CategoryTheory.Conj

/-! # Cohomological augmentation and the degree-zero classes -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

namespace CupAugmentation

open ShiftedEnd

section

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

def transport (F : C ⥤ D) [F.Additive] [F.Full] [F.Faithful]
    {U : C} {V : D} (e : F.obj U ≅ V) : End U ≃+* End V :=
  (RingEquiv.ofBijective (F.mapEndRingHom U)
    ((Functor.FullyFaithful.ofFullyFaithful F).mulEquivEnd U).bijective).trans e.conjRingEquiv

end

lemma negative_single {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    (U : C) (i : ℤ) (hi : i < 0) :
    Subsingleton (ShiftedHom ((DerivedCategory.singleFunctor C 0).obj U)
      ((DerivedCategory.singleFunctor C 0).obj U) i) := by
  have := DerivedCategory.TStructure.t.isGE_shift ((DerivedCategory.singleFunctor C 0).obj U)
    0 i (-i)
  exact ⟨fun f g => (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f 0 (-i)
    (by omega) inferInstance this).trans
    (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g 0 (-i) (by omega) inferInstance this).symm⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

open AdicSheaf in
def endFunctions (X : Scheme.{u}) : End (AdicSheaf.unit ℓ X) ≃+*
    PadicAlgCl.locallyFiniteFunctions ℓ X where
  toFun f := unitEndFun f.asHom
  invFun a := .of (unitMul a)
  left_inv f := End.ext (unitEndFun_injective (unitEndFun_unitMul (unitEndFun f.asHom)))
  right_inv := unitEndFun_unitMul
  map_add' f g := unitEndFun_add f.asHom g.asHom
  map_mul' f g := (unitEndFun_comp g.asHom f.asHom).trans (mul_comm _ _)

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory

variable {K : Type u} [Field K] [IsSepClosed K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

set_option maxHeartbeats 800000 in
def unitIso :
    (DerivedCategory.singleFunctor (Modules ℓ X.left) 0).obj
      ((adicSheafEquivCondensedMod ℓ X.left).functor.obj (AdicSheaf.unit ℓ X.left)) ≅
    (boundedConstructible (coeff ℓ X.left)).ι.obj (𝟙_ (Db ℓ X.left)) := by
  have h := isCommMonObj_condensedRingObj (Profinite.padicAlgClRingObj ℓ) X.left
  let : MonoidalClosed (Modules ℓ X.left) :=
    @CategoryTheory.Mod.monoidalClosed _ _ _ _ _ _ _ _ _ h
  let : SymmetricCategory (Modules ℓ X.left) :=
    @CategoryTheory.Mod.symmetricCategory _ _ _ _ _ _ _ _ _ h
  let : Abelian.HasFunctorialFlatResolution (Modules ℓ X.left) :=
    @CategoryTheory.Mod.hasFunctorialFlatResolution _ _ _ _ _ _ _ _ _ h inferInstance
  exact (DerivedCategory.singleFunctor (Modules ℓ X.left) 0).mapIso
    (adicSheafEquivCondensedModUnitIso ℓ X.left) ≪≫ DerivedCategory.singleFunctorObjUnitIso (Modules ℓ X.left)

set_option maxHeartbeats 800000 in
def endField [ConnectedSpace X.left] : End (𝟙_ (Db ℓ X.left)) ≃+* PadicAlgCl ℓ :=
  (transport (boundedConstructible (coeff ℓ X.left)).ι (U := 𝟙_ (Db ℓ X.left)) (Iso.refl _)).trans <|
    (transport (DerivedCategory.singleFunctor (Modules ℓ X.left) 0) (unitIso ℓ X)).symm.trans <|
    (transport (adicSheafEquivCondensedMod ℓ X.left).functor (U := AdicSheaf.unit ℓ X.left)
      (Iso.refl _)).symm.trans <|
    (endFunctions ℓ X.left).trans (PadicAlgCl.locallyFiniteFunctionsEquiv ℓ X.left).toRingEquiv

omit [IsSepClosed K] [Fact (ringChar K).Prime] [IsSeparated X.hom] in
lemma negative (i : ℤ) (hi : i < 0) : Subsingleton (cupGroup ℓ X i) := by
  let F := (boundedConstructible (coeff ℓ X.left)).ι
  let e := (unitIso ℓ X).symm
  have := negative_single ((adicSheafEquivCondensedMod ℓ X.left).functor.obj
    (AdicSheaf.unit ℓ X.left)) i hi
  exact ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv.trans (Iso.homCongr e
    ((F.commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso e))).subsingleton

variable (K) in
lemma scalar_bijective : Function.Bijective (cupScalar ℓ (point K)) := by
  unfold cupScalar
  rw [toPoint_ext (toPoint (point K)) (𝟙 _), ProperCup.cupPullback_id]
  exact CupKunneth.point_bijective ℓ K

variable (K) in
lemma point_vanish (i : ℤ) (hi : i ≠ 0) : Subsingleton (cupGroup ℓ (point K) i) := by
  have := subsingleton_hom_shift_unit_point ℓ K 0 i (Ne.symm hi)
  exact (Iso.homCongr ((shiftFunctorZero (Db ℓ (point K).left) ℤ).symm.app (𝟙_ _))
    (Iso.refl _)).subsingleton

omit [IsSepClosed K] in
lemma recover [ConnectedSpace X.left] (ε : cupRing ℓ X →+* PadicAlgCl ℓ)
    (hs : ∀ c, ε (cupScalar ℓ X c) = c) (x : cupGroup ℓ X 0) :
    cupScalar ℓ X (ε (incl _ 0 x)) = incl _ 0 x := by
  let u := 𝟙_ (Db ℓ X.left)
  let f := ε.comp (degreeZero u)
  have hinj : Function.Injective f := by
    let e := (endField ℓ X).symm
    have h := (f.comp e.toRingHom).injective
    intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact congrArg e (h hab)
  obtain ⟨y, rfl⟩ := (ShiftedHom.homEquiv 0 rfl).surjective x
  change cupScalar ℓ X (ε (degreeZero u (.of y))) = degreeZero u (.of y)
  rw [CupScalar.scalar_eq]
  apply congrArg (degreeZero u)
  apply hinj
  change ε (degreeZero u (CupScalar.unitScalar ℓ X _)) = ε (degreeZero u (.of y))
  rw [← CupScalar.scalar_eq, hs]

end CupAugmentation

open CupAugmentation

theorem cupAugmentation : CupAugmentationStatement.{u} := by
  intro ℓ _ K _ _ _ _
  have hb := scalar_bijective ℓ K
  refine ⟨hb, ?_⟩
  intro X _ _ _
  refine ⟨negative ℓ X, ?_⟩
  intro s
  let e := RingEquiv.ofBijective (cupScalar ℓ (point K)) hb
  let ε := e.symm.toRingHom.comp (cupPullback ℓ s)
  have he (x : cupRing ℓ X) : cupPullback ℓ s x = cupScalar ℓ (point K) (ε x) :=
    (e.apply_symm_apply _).symm
  have hs (c : PadicAlgCl ℓ) : ε (cupScalar ℓ X c) = c := by
    apply hb.injective
    rw [← he, CupScalar.pullback]
  refine ⟨ε, he, hs, ?_, fun _ => recover ℓ X ε hs⟩
  intro i hi x
  apply hb.injective
  rw [← he, ProperCup.cupPullback_incl, (point_vanish ℓ K i hi).elim (cupMap ℓ i s x) 0,
    map_zero, map_zero]

end Langlands.Ngo.Support

#print axioms Langlands.Ngo.Support.cupAugmentation
