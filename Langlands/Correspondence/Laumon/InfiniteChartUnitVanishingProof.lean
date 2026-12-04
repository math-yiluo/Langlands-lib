import Langlands.Correspondence.Laumon.InfiniteChartLisseReduction
import Langlands.Correspondence.Laumon.InfiniteAffineSubchartAcyclicity
import Langlands.Correspondence.Laumon.NearbyCyclesIntegralVanishing
import Langlands.Correspondence.Laumon.NearbyCyclesLocalAcyclicity
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.EllGroupMonodromyDevissage

/-!
# Nearby and vanishing cycles of the constant Fourier input at infinity

An integral model of the zero-extended Artin–Schreier kernel restricts to the affine
subchart of the chart at `∞'`. Its residue-field reduction is the inverse image of
the torsion kernel. Local acyclicity and the zero stalks on the special fibre imply
vanishing of the nearby cycles there at the residue-field level. Derived
completeness and change of coefficients then give vanishing with `ℚ̄_ℓ`
coefficients. The source of specialization is also zero by extension by zero,
so the vanishing cycles are zero on the affine part of the special fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory PadicAlgCl
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem isZero_of_isZero_leftDerivedUpperStar_top
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X : Scheme.{u}}
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (h : IsZero (L(((⊤ : X.Opens).ι)^*⟦Λ⟧).obj B)) : IsZero B :=
  ((leftDerivedUpperStarId Λ X).app B).isZero_iff.mp
    (((leftDerivedUpperStarCompOfEq Λ (Scheme.toIso_inv_ι X)).app B).isZero_iff.mpr
      (L((X.topIso.inv)^*⟦Λ⟧).map_isZero h))

private def ladicRationalizationPullbackIso
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    {X Y : Scheme.{u}} (p : X ⟶ Y)
    (B₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) Y))) :
    (ladicRationalization ℓ E X).obj (L((p)^*⟦Profinite.padicIntegersRingObj ℓ E.1⟧).obj B₀) ≅
      L((p)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj ((ladicRationalization ℓ E Y).obj B₀) :=
  (L(Mod.extendScalars (coefficientMap (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E)
    X))).mapIso ((derivedUpperStarExtendScalarsIso
      (padicIntegersRingObjToContinuousMapRingObj ℓ E) p).app B₀) ≪≫
    (derivedUpperStarExtendScalarsIso (Profinite.padicSubfieldRingObjToPadicAlgCl ℓ E) p).app _

section AffineSubchart

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "f₁" => infiniteAffineChartProjection k
local notation "ι₀" => endStrictRingHom k
local notation "p" => pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)

private theorem compactSpace_infiniteKernelSourceChart (k : Type u) [Field k] :
    CompactSpace 𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) := by
  have : CompactSpace (fourierDualCompletion k).left :=
    QuasiCompact.compactSpace_of_compactSpace (fourierDualCompletion k).hom
  exact QuasiCompact.compactSpace_of_compactSpace (infiniteAffineProjection k)

private theorem quasiSeparatedSpace_infiniteKernelSourceChart (k : Type u) [Field k] :
    QuasiSeparatedSpace 𝔸(PUnit.{u + 1}; (fourierDualCompletion k).left) := by
  have : QuasiSeparatedSpace (fourierDualCompletion k).left :=
    quasiSeparatedSpace_of_quasiSeparated (fourierDualCompletion k).hom
  exact quasiSeparatedSpace_of_quasiSeparated (infiniteAffineProjection k)

set_option maxHeartbeats 600000 in
/-- The nearby cycles of the unshifted unit kernel vanish on the strict affine subchart
given an integral model with torsion reduction and the finite-coefficient comparison. -/
theorem isZero_chartNearbyCycles_infiniteAffineUnitKernel
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hA : InfiniteFourierTorsionAcyclicity k)
    (hL : LocallyAcyclicNearbyVanishingStatement.{u}) (hM : InfiniteKernelIntegralModelStatement.{u})
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsZero (chartNearbyCycles Λ ι₀ f₁ (L((p)^*⟦Λ⟧).obj
      (L((infiniteKernelSourceChart k)^*⟦Λ⟧).obj
        ((extendedFourierKernel k ℓ ψ).obj (𝟙_ _)).obj))) := by
  obtain ⟨E, B₀, d, hInv, ψ₀, hComplete, hGE, hUnit, ⟨eQ⟩, ⟨eF⟩⟩ := hM k ℓ ψ hψ
  let T := integersResidueField ℓ E.1
  let _ : Invertible (Fintype.card k : ULift.{u + 1} T) := hInv
  let Λ₀ := Profinite.padicIntegersRingObj ℓ E.1
  let a := Profinite.padicIntegersRingObjToResidueField ℓ E.1
  let B₁ := L((p)^*⟦Λ₀⟧).obj B₀
  let B₁F := (L(Mod.extendScalars (coefficientMap a (infiniteAffineChart k)))).obj B₁
  let V : (strictChartSpecial ι₀ f₁).Opens := ⊤
  have hchar : IsUnit (ringChar k : T) := by
    have hd : ringChar k ∣ Fintype.card k := (ringChar.spec k _).1 (Nat.cast_card_eq_zero k)
    have h := isUnit_of_dvd_unit (map_dvd (Nat.castRingHom (ULift.{u + 1} T)) hd)
      (isUnit_of_invertible (Fintype.card k : ULift.{u + 1} T))
    exact h.map (ULift.ringEquiv : ULift.{u + 1} T ≃+* T).toRingHom
  have e₁F : (finiteCoefficientDerivedEquivalence (infiniteAffineChart k) T).functor.obj B₁F ≅
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} T))
        (infiniteAffineChart k)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor _ 0).obj (infiniteAffineTorsionKernel ψ₀)) :=
    (finiteCoefficientDerivedEquivalence _ T).functor.mapIso
      ((derivedUpperStarExtendScalarsIso a p).app B₀) ≪≫
    finiteCoefficientDerivedEquivalenceLeftDerivedUpperStarIso T p eF ≪≫
    (comparisonUpperStar _ _).mapDerivedCategory.mapIso
      (((Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} T)) p).mapDerivedCategorySingleFunctor
        0).app (infiniteFourierTorsionKernel k (ULift.{u + 1} T) ψ₀))
  have hF : IsZero (L((V.ι)^*⟦Profinite.continuousMapRingObj T⟧).obj
      (chartNearbyCycles (Profinite.continuousMapRingObj T) ι₀ f₁ B₁F)) :=
    hL T k hchar _ ι₀ _ f₁ (infiniteAffineTorsionKernel ψ₀) B₁F ⟨e₁F⟩ V (fun Ω _ _ x ↦
      ⟨isZero_sheafFiber_infiniteAffineTorsionKernel ψ₀ (x ≫ V.ι),
        isLocallyAcyclicAtRelative_infiniteAffineChart hR hS hA ψ₀ hUnit
          (strictChartPoint ι₀ f₁ (x ≫ V.ι))⟩)
  have : IsAffine (strictChart ι₀ f₁) := infiniteAffineNearbyTotal_isAffine k
  have : IsAffine (strictChartSpecial ι₀ f₁) := infiniteAffineNearbySpecial_isAffine k
  have : CompactSpace (strictChartSpecial ι₀ f₁) := Scheme.compactSpace_of_isAffine _
  have : QuasiSeparatedSpace (strictChartSpecial ι₀ f₁) := quasiSeparatedSpace_of_isAffine _
  have : IsAffine (V : Scheme.{u}) :=
    IsAffine.of_isIso (Scheme.topIso (strictChartSpecial ι₀ f₁)).hom
  have := compactSpace_infiniteKernelSourceChart k
  have := quasiSeparatedSpace_infiniteKernelSourceChart k
  have := isGE_leftDerivedUpperStar_obj Λ₀ p B₀ d
  have hQ := isZero_restrict_chartNearbyCycles_padicAlgCl_of_residueField
    (ι := ι₀) f₁ ℓ E V B₁ (derivedCompleteIntegers_leftDerivedUpperStar_obj p hComplete) d hF
  let Ψ := L((strictChartProjection ι₀ f₁)^*⟦Λ⟧) ⋙ (traitNearbyModel ι₀ f₁).nearbyCycles Λ
  exact (isZero_of_isZero_leftDerivedUpperStar_top Λ (Ψ.obj _) hQ).of_iso
    (Ψ.mapIso (ladicRationalizationPullbackIso ℓ E p B₀ ≪≫ L((p)^*⟦Λ⟧).mapIso eQ)).symm

end AffineSubchart

/-- The unit kernel has zero vanishing cycles on the affine part of the special fibre
at `∞'`, assuming torsion local acyclicity, its finite-coefficient nearby-cycles
comparison and an integral model with torsion reduction. -/
theorem infiniteFourierUnitVanishing_of_torsion
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hA : InfiniteFourierTorsionAcyclicityStatement.{u})
    (hL : LocallyAcyclicNearbyVanishingStatement.{u}) (hM : InfiniteKernelIntegralModelStatement.{u}) :
    InfiniteFourierUnitVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  let Λ := Profinite.padicAlgClRingObj ℓ
  let f₁ := infiniteAffineChartProjection k
  let f₂ := fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)
  let ι := endStrictRingHom k
  let p := pullback.fst (infiniteAffineProjection k) (infiniteFourierTargetTrait k)
  let m := infiniteAffineChartMap k
  let K := 𝟙_ (Dᵇc((fourierLine k).left)⟦Λ⟧)
  let B := infiniteFourierChartKernel ℓ ψ K
  let C := ((extendedFourierKernel k ℓ ψ).obj K).obj
  let C₁ := L((p)^*⟦Λ⟧).obj (L((infiniteKernelSourceChart k)^*⟦Λ⟧).obj C)
  let Ψ := L((strictChartProjection ι f₁)^*⟦Λ⟧) ⋙ (traitNearbyModel ι f₁).nearbyCycles Λ
  have : Ψ.CommShift ℤ := by
    dsimp only [Ψ, NearbyCyclesModel.nearbyCycles]
    infer_instance
  apply (isZero_upperStar_vanishingCycles_iff (ι := ι) Λ m (infiniteAffineChartMap_snd k)
    (infiniteFourierLisseSpecialOpen k ⊤) (infiniteFourierLisseSpecialOpen_top k) B).2
  have hC : IsZero (Ψ.obj C₁) :=
    isZero_chartNearbyCycles_infiniteAffineUnitKernel ℓ hR hS (hA k) hL hM ψ hψ
  let e : L((m)^*⟦Λ⟧).obj B ≅ (shiftFunctor _ (1 : ℤ)).obj C₁ :=
    ((pullbackSquareComparison Λ (isPullback_infiniteAffineChartMap k).toCommSq).symm).app
      ((shiftFunctor _ (1 : ℤ)).obj C) ≪≫
    ((L((infiniteKernelSourceChart k)^*⟦Λ⟧) ⋙ L((p)^*⟦Λ⟧)).commShiftIso (1 : ℤ)).app C
  have htarget : IsZero (chartNearbyCycles Λ ι f₁ (L((m)^*⟦Λ⟧).obj B)) :=
    ((shiftFunctor _ (1 : ℤ)).map_isZero hC).of_iso
      (Ψ.mapIso e ≪≫ (Ψ.commShiftIso (1 : ℤ)).app C₁)
  let ms := strictChartSpecialMap ι m (infiniteAffineChartMap_snd k)
  let mt := strictChartMap ι m (infiniteAffineChartMap_snd k)
  let i₁ := (traitNearbyModel ι f₁).i
  let i₂ := (traitNearbyModel ι f₂).i
  have hsquare : CommSq ms i₁ i₂ mt :=
    (isPullback_strictChartSpecialMap ι m (infiniteAffineChartMap_snd k)).flip.toCommSq
  have hproj : CommSq mt (strictChartProjection ι f₁) (strictChartProjection ι f₂) m :=
    ⟨strictChartMap_projection ι m (infiniteAffineChartMap_snd k)⟩
  have hsource : IsZero (L((i₁)^*⟦Λ⟧).obj
      (strictChartPullback Λ ι f₁ (L((m)^*⟦Λ⟧).obj B))) :=
    (L((ms)^*⟦Λ⟧).map_isZero (isZero_infiniteFourierChartKernel_special ℓ ψ K)).of_iso
      (L((i₁)^*⟦Λ⟧).mapIso ((pullbackSquareComparison Λ hproj).app B) ≪≫
        (pullbackSquareComparison Λ hsquare).app (strictChartPullback Λ ι f₂ B))
  exact ⟨⟨0, hsource.eq_of_src _ _, htarget.eq_of_src _ _⟩⟩

end Langlands.Henniart.Laumon
