import Langlands.Geometry.Perverse.ArithmeticVanishing
import Langlands.Geometry.Perverse.WeilVanishingProof
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraDerivedExactLift

/-! # Identifying geometric pullback and using the Weil vanishing criterion -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Langlands.Henniart.Laumon
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

private def carrierComparison
    {A B C D E G H : Type*} [Category A] [Category B] [Category C] [Category D]
    [Category E] [Category G] [Category H]
    {R : A ⥤ B} {I : B ⥤ C} {W : C ⥤ D} {U : C ⥤ E} {T : E ⥤ G}
    {V : D ⥤ G} {J : A ⥤ H} {S : H ⥤ D} {L : H ⥤ G}
    (a : W ⋙ V ≅ U ⋙ T) (b : R ⋙ I ⋙ W ≅ J ⋙ S) (c : S ⋙ V ≅ L) :
    R ⋙ (I ⋙ U) ⋙ T ≅ J ⋙ L :=
  Functor.isoWhiskerLeft (R ⋙ I) a.symm ≪≫ Functor.isoWhiskerRight b V ≪≫
    Functor.isoWhiskerLeft J c

private def pullInclusionIso {Z Y : Scheme.{u}} (p : Z ⟶ Y) :
    pull ℓ p ⋙ (boundedConstructible _).ι ≅ (boundedConstructible _).ι ⋙
      L((p)^*⟦Profinite.padicAlgClRingObj ℓ⟧) :=
  (boundedConstructible _).liftCompιIso _
    (fun K ↦ boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ p K.obj K.property)

section

variable (Z : Scheme.{u}) [Z.Over (Spec (.of k))]

local instance (priority := 31000) (Y : Scheme.{u}) :
    HasDerivedCategory.{u + 1} (AdicSheaf ℓ Y) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) :
    HasDerivedCategory.{u + 1} (Endofunctor.IsoAlgebra
      (WeilSheaf.frobeniusPullback k ℓ Z)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

local instance (priority := 31000) {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) :
    HasDerivedCategory.{u + 1} (Endofunctor.IsoAlgebra
      (CondensedRing.lowerStar (Profinite.padicAlgClRingObj ℓ)
        s.geometricGaloisFrobenius.asIso.inv)) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

private def descentForgetIso {Y : Scheme.{u}} (s : Y ⟶ Spec (.of k)) :
    (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) s).mapDerivedCategory ⋙
        (Endofunctor.IsoAlgebra.forget _).mapDerivedCategory ≅
      L((s.geometricFiberProj)^*⟦Profinite.padicAlgClRingObj ℓ⟧) :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    (CondensedRing.leftDerivedUpperStarIsoMapDerivedCategory
      (Profinite.padicAlgClRingObj ℓ) s.geometricFiberProj).symm

private def changeModelForgetIso :
    (ProEtaleWeilSheaf.derivedEquivCondensed k ℓ Z).functor ⋙
        (Endofunctor.IsoAlgebra.forget _).mapDerivedCategory ≅
      (Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ Z)).mapDerivedCategory ⋙
        (adicSheafDerivedEquivCondensedMod ℓ (Z ↘ Spec (.of k)).geometricFiber).functor :=
  Endofunctor.IsoAlgebra.derivedExactForgetCommIso
    (ProEtaleWeilSheaf.condensedFrobeniusComparison k ℓ Z)

end

/-- The underlying geometric complex of Weil realization in condensed coefficients. -/
def geometricRealizationIso :
    weilRealization k ℓ X ⋙ WeilComplex.forget ⋙
        (adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber).functor ≅
      pull ℓ X.hom.geometricFiberProj ⋙ (boundedConstructible _).ι := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let r := WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ) (X := X.left)
  let c := carrierComparison (changeModelForgetIso (k := k) ℓ X.left) r
    (descentForgetIso ℓ (X.left ↘ Spec (.of k)))
  exact c ≪≫ (pullInclusionIso ℓ X.hom.geometricFiberProj).symm

private lemma map_zero_iff_of_iso {C D E G : Type*}
    [Category C] [Category D] [Category E] [Category G]
    [HasZeroMorphisms D] [HasZeroMorphisms E] [HasZeroMorphisms G]
    {P : C ⥤ D} {Q : C ⥤ E} {F : D ⥤ G} {H : E ⥤ G}
    (hF : F.FullyFaithful) (hH : H.FullyFaithful)
    (e : P ⋙ F ≅ Q ⋙ H) {A B : C} (f : A ⟶ B) : Q.map f = 0 ↔ P.map f = 0 := by
  have := hF.faithful
  have := hH.faithful
  have := hF.full
  have := hH.full
  rw [← H.map_eq_zero_iff, ← F.map_eq_zero_iff, ← Q.comp_map, ← P.comp_map]
  rw [← cancel_epi (e.hom.app A), ← e.hom.naturality, comp_zero]
  exact ⟨fun h ↦ (cancel_mono (e.hom.app B)).mp (h.trans zero_comp.symm),
    fun h ↦ by rw [h, zero_comp]⟩

theorem arithmeticVanishing : ArithmeticVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let R := weilRealization k ℓ X
  let e := geometricRealizationIso ℓ X
  let E := adicSheafDerivedEquivCondensedMod ℓ X.hom.geometricFiber
  have hz {K M : Db ℓ X.left} (f : K ⟶ M) :=
    map_zero_iff_of_iso (P := R ⋙ WeilComplex.forget) (Q := pull ℓ X.hom.geometricFiberProj)
      E.fullyFaithfulFunctor (boundedConstructible _).fullyFaithfulι e f
  refine ⟨⟨e⟩, fun K M f ↦ hz f, ?_⟩
  intro ι v w K M i hK hM hgap f
  apply (hz f).2
  let s := (weilRealizationShiftIso ℓ X i).app M
  have hg := ((weilVanishing k ℓ X.left).2 (R.obj K) (R.obj M)).2 ι v w i hK hM hgap
    (R.map f ≫ s.hom)
  apply (cancel_mono (WeilComplex.forget.map s.hom)).mp
  exact (WeilComplex.forget.map_comp _ _).symm.trans (hg.trans zero_comp.symm)

end Langlands.Geometry.Perverse
