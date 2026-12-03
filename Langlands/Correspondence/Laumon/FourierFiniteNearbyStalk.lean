import Langlands.Correspondence.Laumon.FourierFiniteCycleStalks
import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.StrictlyHenselianDerivedSections
import Langlands.Correspondence.Laumon.GenericRankUpperStarIso
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.LocalTermsBounds

/-!
# The nearby stalk at a finite Fourier target

On the strict identity chart, taking the stalk of nearby cycles at the special point gives
the coefficient complex of the input at the geometric generic point of the trait.
-/

noncomputable section

universe u

open CategoryTheory Limits MonObj AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section NearbyComplex

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (κ : Type u) [Field κ] [Finite κ]

local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "ι" => endStrictRingHom κ
local notation "π₀" => Spec.map (CommRingCat.ofHom ι)

set_option maxHeartbeats 900000 in
/-- The coefficient complex of the nearby stalk on the identity chart equals the
derived coefficient sections of the pullback to the geometric generic point. -/
def finiteFourierTargetNearbyCoefficientComplexIso
    (B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (Spec (.of (endRing κ)))) Ab.{u + 1})
      (condensedRingObj Λ (Spec (.of (endRing κ)))))) :
    pointStalkComplex Λ f₀ (chartNearbyCycles Λ ι f₀ B) (finiteFourierTargetPoint κ) ≅
      (condensedRingCoefficientSections Λ (Spec (.of (endGenericClosure κ)))).rightDerivedFunctor.obj
        (L((fourierStrictGenericPoint κ ≫ π₀)^*⟦Λ⟧).obj B) := by
  let N := traitNearbyModel ι f₀
  let x := finiteFourierTargetPoint κ
  let s := strictTraitSpecialPoint κ
  let t : Spec (.of (strictResidueRing κ)) ⟶ strictChart ι f₀ := x ≫ N.i
  let q := finiteFourierTargetChartIso κ
  let d := finiteFourierTargetGenericFibreIso κ
  let p := strictChartProjection ι f₀
  let ε' : traitNearbyGeneric ι f₀ ⟶ strictChart ι f₀ := N.ε
  let G := fun X : Scheme.{u} ↦ (condensedRingCoefficientSections Λ X).rightDerivedFunctor
  let D := L((ε')^*⟦Λ⟧).obj (L((p)^*⟦Λ⟧).obj B)
  let C := R((N.j)_*⟦Λ⟧).obj D
  have hs : s ≫ q.inv = t := by
    have hq : t ≫ q.hom = s := finiteFourierTargetPoint_comp_chartIso κ
    rw [← hq, Category.assoc, q.hom_inv_id, Category.comp_id]
  have hgen : (d.inv ≫ ε') ≫ p = fourierStrictGenericPoint κ ≫ π₀ := by
    have hq : q.hom ≫ π₀ = p := by
      exact (pullback.condition (f := f₀) (g := π₀)).symm.trans (Category.comp_id _)
    have hd : ε' ≫ q.hom = d.hom ≫ fourierStrictGenericPoint κ :=
      finiteFourierTargetGenericFibreIso_comp κ
    calc
      _ = d.inv ≫ (ε' ≫ q.hom) ≫ π₀ := by rw [Category.assoc, Category.assoc, hq]
      _ = _ := by rw [hd, Category.assoc, d.inv_hom_id_assoc]
  let eS := (leftDerivedUpperStarComp Λ x N.i).symm.app C ≪≫
    ((leftDerivedUpperStarCompOfEq Λ hs).app C)
  let eG := (leftDerivedUpperStarComp Λ d.inv ε').symm.app _ ≪≫
    ((leftDerivedUpperStarCompOfEq Λ hgen).symm.app B)
  let := (isField_strictResidueRing (k := κ)).toField
  have hC := isAlgClosed_endConstants κ
  have : IsAlgClosed (strictResidueRing κ) :=
    IsAlgClosed.of_ringEquiv (endConstants κ) _ (strictConstantsResidueEquiv κ)
  exact (rightDerivedLowerStarCompCoefficientSectionsIso Λ
      (toSpecZ (Spec (.of (strictResidueRing κ))))).app _ ≪≫
    (G (Spec (.of (strictResidueRing κ)))).mapIso eS ≪≫
    (strictlyHenselianDerivedCoefficientSectionsIso Λ s (strictTraitSpecialPoint_closedPoint κ)).app _ ≪≫
    derivedCoefficientSectionsUpperStarIsoOfIsIso Λ q.inv C ≪≫
    (rightDerivedLowerStarCompCoefficientSectionsIso Λ N.j).app D ≪≫
    (derivedCoefficientSectionsUpperStarIsoOfIsIso Λ d.inv D).symm ≪≫
    (G (Spec (.of (endGenericClosure κ)))).mapIso eG

end NearbyComplex

section GenericRank

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Extending the field of a separably closed point preserves the dimension of a stalk
whose pulled-back adic sheaf is lisse on the point. -/
theorem geometricStalkDimension_comp_fieldExtension
    {X : Scheme.{u}} {F E : Type u} [Field F] [IsSepClosed F] [Field E]
    (α : F →+* E) (H : AdicSheaf ℓ X) (t : Spec (.of F) ⟶ X)
    (h : IsAdicLisseSheaf ((t)^*ᵃ[ℓ].obj H)) :
    geometricStalkDimension H (Spec.map (CommRingCat.ofHom α) ≫ t) =
      geometricStalkDimension H t := by
  let r := Spec.map (CommRingCat.ofHom α)
  have := IsStrictlyHenselianLocalRing.of_isSepClosed F
  obtain ⟨m, ⟨e⟩⟩ := IsAdicLisseSheaf.exists_iso_biproduct_unit_of_isStrictlyHenselian h
  obtain ⟨e'⟩ := nonempty_upperStar_iso_biproduct r ⟨adicUpperStarUnitIso ℓ r⟩ e
  change geometricStalkDimension H (r ≫ t) = _
  rw [← geometricStalkDimension_upperStar ℓ t H r]
  exact (finrank_adicGlobalSections_of_iso_biproduct ℓ (Field.toIsField E) e').trans
    (finrank_adicGlobalSections_of_iso_biproduct ℓ (Field.toIsField F) e).symm

local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

/-- A separably closed point over the generic point of a Noetherian integral scheme
computes the generic stalk dimension of a bounded constructible complex. -/
theorem geometricStalkDimension_eq_genericStalk {X : Scheme.{u}} [IsIntegral X]
    [TopologicalSpace.NoetherianSpace X] {F : Type u} [Field F] [IsSepClosed F]
    (t : Spec (.of F) ⟶ X) (ht : t.base (IsLocalRing.closedPoint F) = genericPoint X)
    (M : Dᵇc(X)⟦Λℓ⟧) (n : ℤ) :
    geometricStalkDimension (curveCohomologySheaf ℓ X M n) t =
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X (curveCohomologySheaf ℓ X M n)) := by
  let H := curveCohomologySheaf ℓ X M n
  let r := Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)))
  let t' := r ≫ t
  have ht' : t'.base (IsLocalRing.closedPoint (AlgebraicClosure F)) = genericPoint X :=
    (congrArg t.base (Subsingleton.elim (α := PrimeSpectrum F) _ _)).trans ht
  obtain ⟨U, hU, hH⟩ := exists_isAdicLisseSheaf_curveCohomologySheaf ℓ X M
  have hgen : genericPoint X ∈ U := by
    obtain ⟨y, hy⟩ := hU
    exact (genericPoint_spec X).mem_open_set_iff U.isOpen |>.mpr ⟨y, trivial, hy⟩
  have : IrreducibleSpace U := inferInstance
  have hdim := geometricStalkDimension_comp_fieldExtension ℓ (algebraMap F (AlgebraicClosure F))
    H t (isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ t M n)
  have hEq := finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf U (hH n)
    t' (ht' ▸ hgen) (genericGeometricPoint X) (genericGeometricPoint_base X ▸ hgen)
  exact hdim.symm.trans (hEq.trans (genericStalk_finrank_eq ℓ X H).symm)

end GenericRank

theorem finiteTargetNearbyStalk : FiniteTargetNearbyStalkStatement.{u} := by
  intro k _ _ ℓ _ _ M κ _ _ _ a n
  let Λℓ := Profinite.padicAlgClRingObj.{u} ℓ
  let G := (condensedRingCoefficientSections Λℓ (Spec (.of (endGenericClosure κ)))).rightDerivedFunctor
  let t := finiteFourierTargetGenericPoint k a
  let b := finiteFourierTargetTrait k κ a
  let q := fourierStrictGenericPoint κ ≫ Spec.map (CommRingCat.ofHom (endStrictRingHom κ))
  have ht : q ≫ b = t := Category.assoc _ _ _
  let e := finiteFourierTargetNearbyCoefficientComplexIso Λℓ κ (finiteTargetTraitComplex ℓ a M) ≪≫
    G.mapIso ((leftDerivedUpperStarCompOfEq Λℓ ht).symm.app M.obj) ≪≫
    (rightDerivedLowerStarCompCoefficientSectionsIso Λℓ
      (toSpecZ (Spec (.of (endGenericClosure κ))))).symm.app _
  let φ := ((DerivedCategory.homologyFunctor _ n).mapIso e).toLinearEquiv
  have hF := Field.toIsField (endGenericClosure κ)
  have hs : IsSepClosed (endGenericClosure κ) := IsSepClosure.sep_closed (endField κ)
  have hs' : letI := hF.toField; IsSepClosed (endGenericClosure κ) :=
    @IsSepClosed.of_ringEquiv _ _ (endGenericClosure κ).toField hF.toField
      (RingEquiv.refl _) hs
  obtain ⟨hFinite, hRank⟩ :=
    finite_finrank_pointSectionsCohomology_leftDerivedUpperStar ℓ hF hs' t M n
  exact ⟨(Module.Finite.equiv_iff φ).2 hFinite,
    φ.finrank_eq.trans (hRank.trans
      (geometricStalkDimension_eq_genericStalk ℓ t (finiteFourierTargetGenericPoint_base k a) M n))⟩

end Langlands.Henniart.Laumon
