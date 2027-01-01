import Langlands.Geometry.Perverse.WeightTestsAndSquare
import Langlands.Geometry.Perverse.AffineUpperProof
import Langlands.Geometry.Perverse.ArithmeticMixedProof
import Langlands.Geometry.Perverse.OrdinaryBoundsProof
import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import WeilConjectures.PoincareDuality.Poincare
import WeilConjectures.TraceFormula.PurityDevissage
import Langlands.Geometry.Perverse.DualRealization

/-! # Affine vanishing for realized perverse objects -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CategoryTheory.Limits
open Langlands.Henniart.Laumon AlgebraicGeometry.ProEtale.CondensedRing MonoidalClosed
open scoped CategoryTheory.Obj CategoryTheory.Functor CategoryTheory.Pretriangulated.Opposite

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [local instance] boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)]

section

variable {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

set_option maxHeartbeats 1200000 in
def etalePurity (j : Y ⟶ X) [Etale j.left] (M : Db ℓ X.left) :
    (pull ℓ j.left).obj M ≅ (boundedConstructibleUpperShriek ℓ j).obj M := by
  let e : (boundedConstructibleUpperShriek ℓ j).obj (𝟙_ _) ≅ 𝟙_ _ :=
    boundedConstructibleSmoothPurityIso ℓ j 0 ≪≫ ObjectProperty.isoMk _
      ((shiftFunctorZero' _ _ (by simp)).app (ProEtale.tateTwistDerived Y.left ℓ 0) ≪≫
        tateTwistDerivedZeroIso ℓ Y.left)
  have hi := isIso_upperShriekUnitTensorMap_of_smooth ℓ j M
  exact (ρ_ _).symm ≪≫ tensorIso (Iso.refl _) e.symm ≪≫
    @asIso _ _ _ _ (upperShriekUnitTensorMap ℓ j M) hi

set_option maxHeartbeats 1200000 in
lemma heart_pull_etale [PerfectField k] (j : Y ⟶ X) [Etale j.left] (A : Heart ℓ X.left) :
    heart ℓ Y.left ((pull ℓ j.left).obj A.obj) := by
  refine ⟨le_pull_etale ℓ X.hom j.left A.obj A.property.1, ?_⟩
  apply (middleDuality k ℓ Y 0 _).2.2.mpr
  rw [neg_zero]
  apply (le ℓ Y.left 0).prop_of_iso
    (etalePurity ℓ j (verdierDual ℓ (X := X) A.obj) ≪≫ shriekDualIso ℓ j A.obj)
  apply le_pull_etale ℓ X.hom j.left
  simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.2.mp A.property.2

end

variable [Fintype k]

section

variable (U : Over (Spec (.of k))) [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    [IsSeparated U.hom] [IsAffine U.left]

private abbrev structureArrow : U ⟶ point k :=
  Over.homMk U.hom (Category.comp_id _)

set_option maxHeartbeats 1200000 in
private lemma affineDegrees (K : Db ℓ U.left) (hK : heart ℓ U.left K) :
    ((boundedConstructibleLowerStar ℓ (structureArrow U)).obj K).obj.IsLE 0 ∧
    ((boundedConstructibleLowerShriek ℓ (structureArrow U)).obj K).obj.IsGE 0 := by
  let a := structureArrow U
  have ha : IsAffineHom a.left := inferInstanceAs (IsAffineHom U.hom)
  have hf : LocallyOfFiniteType a.left := ‹LocallyOfFiniteType U.hom›
  have h : PushStable ℓ a.left := boundedConstructible_rightDerivedLowerStar_obj ℓ a
  have hd := topologicalKrullDim_le_of_smoothOfRelativeDimension (𝟙 (Spec (.of k))) 0
  constructor
  · exact ordinary_of_le ℓ _ 0 (affineUpper k (.inl inferInstance) ℓ Fact.out
      _ _ (point k).hom a.left h K 0 hK.1)
  · suffices hg : ge ℓ (point k).left 0 ((boundedConstructibleLowerShriek ℓ a).obj K) by
      simpa only [Nat.cast_zero, sub_zero] using (ordinary_of_ge ℓ _ 0 0 hd hg)
    apply (middleDuality k ℓ (point k) 0 _).2.2.mpr
    have hh := affineUpper k (.inl inferInstance) ℓ Fact.out _ _ (point k).hom a.left h _
      (-0) ((middleDuality k ℓ U 0 K).2.2.mp hK.2)
    have hi := isIso_verdierExchange ℓ a K (dualizingComplex ℓ (point k))
    let e := ((boundedConstructibleHom ℓ U).obj (Opposite.op K)).mapIso
      (upperShriekDualizingComplexIso ℓ a).symm
    let b := (boundedConstructibleLowerStar ℓ a).mapIso e ≪≫
      @asIso _ _ _ _ (verdierExchange ℓ a K (dualizingComplex ℓ (point k))) hi
    exact (le ℓ (point k).left (-0)).prop_of_iso b hh

set_option maxHeartbeats 1600000 in
lemma affineRealized (K : Db ℓ U.left) (hK : heart ℓ U.left K)
    (i j : ℤ) (hi : 0 < i) (hj : j < 0) :
    letI : LocallyOfFiniteType (U.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType U.hom›
    letI : QuasiCompact (U.left ↘ Spec (.of k)) := ‹QuasiCompact U.hom›
    letI : IsSeparated (U.left ↘ Spec (.of k)) := ‹IsSeparated U.hom›
    let W := (weilRealization k ℓ U).obj K
    IsZero ((WeilComplex.homologySheaf i).obj
      ((WeilComplex.derivedLowerStar (U.left ↘ Spec (.of k))).obj W)) ∧
      IsZero ((WeilComplex.homologySheaf j).obj
        ((WeilComplex.derivedLowerShriek k ℓ (U.left ↘ Spec (.of k))).obj W)) := by
  let a := structureArrow U
  have hs : IsSeparated a.left := ‹IsSeparated U.hom›
  have hf : LocallyOfFiniteType a.left := ‹LocallyOfFiniteType U.hom›
  have hq : QuasiCompact a.left := ‹QuasiCompact U.hom›
  have h : PushStable ℓ a.left := boundedConstructible_rightDerivedLowerStar_obj ℓ a
  obtain ⟨hle, hge⟩ := affineDegrees ℓ U K hK
  let F := (ProEtale.adicSheafEquivCondensedMod ℓ (point k).left).inverse
  constructor
  · let e := (realizationPushIso a h).app K
    refine IsZero.of_iso ?_ ((WeilComplex.homologySheaf i).mapIso e.symm)
    apply (isZero_homologySheaf_weilRealization_iff k ℓ (point k) _ i).mpr
    exact F.map_isZero ((DerivedCategory.isLE_iff _ _).mp hle i hi)
  · let e := (weilRealizationLowerShriekIso ℓ a (compactificationOverField a)).app K
    refine IsZero.of_iso ?_ ((WeilComplex.homologySheaf j).mapIso e.symm)
    apply (isZero_homologySheaf_weilRealization_iff k ℓ (point k) _ j).mpr
    exact F.map_isZero ((DerivedCategory.isGE_iff _ _).mp hge j hj)

end

set_option maxHeartbeats 1800000 in
private lemma vanishingOnTest {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (A : Heart ℓ X.left)
    {U : Scheme.{u}} [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]
    [QuasiCompact (U ↘ Spec (.of k))] [IsSeparated (U ↘ Spec (.of k))] [IsAffine U]
    (j : U ⟶ X.left) [j.IsOver (Spec (.of k))] [Etale j] :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let K := (weilRealization k ℓ X).obj A.obj
    let F := WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k)) ⋙
      WeilComplex.homologySheaf (-1)
    IsZero (F.obj ((WeilComplex.upperStar j).obj K)) ∧
      IsZero (F.obj ((WeilComplex.upperStar j).obj (weilDual K))) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let Y := Over.mk (U ↘ Spec (.of k))
  have : LocallyOfFiniteType Y.hom := ‹LocallyOfFiniteType (U ↘ Spec (.of k))›
  have : QuasiCompact Y.hom := ‹QuasiCompact (U ↘ Spec (.of k))›
  have : IsSeparated Y.hom := ‹IsSeparated (U ↘ Spec (.of k))›
  have : IsAffine Y.left := ‹IsAffine U›
  let f : Y ⟶ X := Over.homMk j (comp_over j (Spec (.of k)))
  have : Etale f.left := ‹Etale j›
  let F := WeilComplex.derivedLowerShriek k ℓ (U ↘ Spec (.of k)) ⋙
    WeilComplex.homologySheaf (-1)
  obtain ⟨_, hA⟩ := affineRealized ℓ Y _ (heart_pull_etale ℓ f A) 1 (-1)
    (by decide) (by decide)
  refine ⟨hA.of_iso (F.mapIso ((weilRealizationUpperStarIso ℓ f).app A.obj).symm), ?_⟩
  let D : Heart ℓ X.left := ⟨verdierDual ℓ (X := X) A.obj, by
    constructor
    · simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.2.mp A.property.2
    · simpa only [neg_zero] using (middleDuality k ℓ X 0 A.obj).2.1.mp A.property.1⟩
  obtain ⟨e⟩ := dualRealization X A.obj
  obtain ⟨_, hD⟩ := affineRealized ℓ Y _ (heart_pull_etale ℓ f D) 1 (-1)
    (by decide) (by decide)
  exact hD.of_iso (F.mapIso (((WeilComplex.upperStar j).mapIso e.symm) ≪≫
    ((weilRealizationUpperStarIso ℓ f).app D.obj).symm))

omit [Fact (ringChar k).Prime] in
/-- Affine Artin vanishing on every étale test, including for the Weil dual. -/
theorem testVanishing : TestVanishing k ℓ := by
  let : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  intro X _ _ _ A
  constructor
  · intro U _ _ _ _ _ j _ _
    exact (vanishingOnTest ℓ (X := X) A j).1
  · intro U _ _ _ _ _ j _ _
    exact (vanishingOnTest ℓ (X := X) A j).2

/-- The remaining inputs after affine Artin vanishing. -/
theorem weightSubquotients_of_detection_and_square
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ι : PadicAlgCl ℓ →+* ℂ), TestDetection ι k ∧ SquareBounds ι k) :
    WeightSubquotientsStatement.{u} := by
  apply weightSubquotients_of_tests_and_square
  intro k _ _ ℓ _ _ ι
  exact ⟨testVanishing ℓ, h k ℓ ι⟩

end Langlands.Geometry.Perverse.WeightAmplification
