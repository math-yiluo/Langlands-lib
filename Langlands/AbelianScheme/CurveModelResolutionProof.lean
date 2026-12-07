import Langlands.AbelianScheme.CurveModelResolutionGenericFibre
import Langlands.AbelianScheme.CurveModelResolutionStatement
import Langlands.AlgebraicGeometry.CurveModelNormalization
import Langlands.AlgebraicGeometry.DvrModelRegularLocus
import Langlands.AlgebraicGeometry.NormalSurfaceResolutionProof
import Langlands.AlgebraicGeometry.NormalSurfaceResolutionStatement
import Langlands.CommutativeAlgebra.NormalCompletionOfEssFiniteTypeProof
import Langlands.CommutativeAlgebra.NormalCompletionOfEssFiniteTypeStatement

/-! # Resolution of a proper model of a smooth curve over a discrete valuation ring -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.AlgebraicGeometry Langlands.CommutativeAlgebra

namespace Langlands.AbelianScheme

private abbrev AnalyticNormalityOver (R : Type u) [CommRing R] : Prop :=
  ∀ (A : Type u) [CommRing A] [IsLocalRing A] [Algebra R A] [Algebra.EssFiniteType R A],
    IsNormalRing A → IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A)

private theorem analyticNormality_stalk {R : Type u} [CommRing R] (h : AnalyticNormalityOver R)
    {Z : Scheme.{u}} [IsNormal Z]
    (p : Z ⟶ Spec (.of R)) [LocallyOfFiniteType p] (z : Z) :
    IsNormalRing (AdicCompletion (IsLocalRing.maximalIdeal (Z.presheaf.stalk z))
      (Z.presheaf.stalk z)) := by
  let t : PrimeSpectrum R := p z
  have : t.asIdeal.IsPrime := t.isPrime
  let B := (Spec (.of R)).presheaf.stalk t
  let A := Z.presheaf.stalk z
  let : Algebra R B := StructureSheaf.stalkAlgebra R t
  have : IsLocalization.AtPrime B t.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R t
  have : Algebra.EssFiniteType R B := Algebra.EssFiniteType.of_isLocalization B t.asIdeal.primeCompl
  let : Algebra B A := (p.stalkMap z).hom.toAlgebra
  have : Algebra.EssFiniteType B A := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap p z
  let : Algebra R A := ((p.stalkMap z).hom.comp (algebraMap R B)).toAlgebra
  have : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.EssFiniteType R A := Algebra.EssFiniteType.comp R B A
  have : IsIntegrallyClosed A := IsNormal.stalk_normal z
  exact h A (IsNormalRing.of_isIntegrallyClosed A)

private theorem curveModelResolution_of_dvrAnalyticNormality
    (hAnalytic : ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
      [IsAdicComplete (IsLocalRing.maximalIdeal A) A], AnalyticNormalityOver A)
    (hResolve : NormalSurfaceResolutionStatement.{u}) : CurveModelResolutionStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c p i hc hproper hflat hi
  have : IsIntegral C := isIntegral_smoothProperCurve hc
  have : SmoothOfRelativeDimension 1 c := hc.1
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsIntegral X := isIntegral_of_smoothProperCurve_genericFibre hc hi
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  let hX := finite_irreducibleComponents_of_isCompact X
  let N := X.normalizationScheme hX
  let ν : N ⟶ X := X.stacksNormalization hX
  let q := ν ≫ p
  have : Smooth (pullback.snd p (Spec.algebraMap R (FractionRing R))) :=
    smooth_genericFibre_of_isPullback R p c hi
  have : IsFinite ν := isFinite_normalization_of_smoothGenericFibre_dvr R p hX
  have : IsProper q := inferInstanceAs (IsProper (ν ≫ p))
  have : IsIntegral N := Scheme.isIntegral_normalizationScheme X hX
  have : IsNormal N := Scheme.isNormal_normalizationScheme X hX
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian q
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace q
  have : IsNoetherian N := ⟨⟩
  obtain ⟨jN, hN, hjN⟩ := normalization_smoothGenericFibre hX hi
  have hN' : IsPullback jN c q (Spec.algebraMap R K) := hN
  have : Flat q := flat_of_integral_specifiedGenericFibre hN'
  have hd : topologicalKrullDim N ≤ 2 := by
    have hdC : topologicalKrullDim C ≤ (1 : ℕ) := by
      simpa using (topologicalKrullDim_smoothProperCurve hc).le
    simpa only [Nat.cast_one, show (1 : WithBot ℕ∞) + 1 = 2 by decide] using
      topologicalKrullDim_le_succ_of_flat_dvr_model q hN' 1 hdC
  have hsing := finite_singularPoints_dvr_model hN' hd
  have hn := (normal_completedStalks_iff_dvrCompletion_closedFibre hN').mpr (by
    let O := AdicCompletion (IsLocalRing.maximalIdeal R) R
    let g := Spec.algebraMap R O
    have : IsNormal (pullback q g) := isNormal_pullback_normalization_dvrCompletion R p hX
    intro Y π y _
    exact analyticNormality_stalk (hAnalytic O) (pullback.snd q g) y)
  obtain ⟨Y, r, hY, hreg, hr, hbir⟩ := hResolve N hd hsing (fun x _ => hn x)
  obtain ⟨j, hModel, hj⟩ := exists_regularProperModel_of_properBirational hc hN' r hbir
  exact ⟨Y, r ≫ ν, j, inferInstance, by simpa only [Category.assoc] using hModel,
    by rw [← Category.assoc, hj, hjN]⟩

/-- A proper flat model of a smooth proper geometrically connected curve over a discrete
valuation ring is dominated by a regular proper model, by a proper morphism compatible with the
given generic fibre (Stacks Project, *Semistable Reduction*, Lemma 8.3, tag 0C2U). -/
theorem curveModelResolution : CurveModelResolutionStatement.{u} :=
  curveModelResolution_of_dvrAnalyticNormality
    (fun A _ _ _ _ B _ _ _ _ hn => normalCompletionOfEssFiniteType A B hn)
    normalSurfaceResolution

end Langlands.AbelianScheme
