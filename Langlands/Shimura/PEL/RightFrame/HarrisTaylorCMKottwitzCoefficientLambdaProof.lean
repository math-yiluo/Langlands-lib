import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientPurity
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerLisse
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerCohomologyFrobenius
import Langlands.Geometry.EtaleFrobeniusStalkPowerReduction

/-! # Projection of the Harris coefficients to one place -/

noncomputable section

universe wS wR

open _root_.CategoryTheory _root_.CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry
open Langlands.Global AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.RestrictedLevelColimit
open Langlands.AlgebraicGeometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)
  (U : SmallCMLevel D)

open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Geometry.EtaleSmoothProperPurity
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open Langlands.LinearAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

open Langlands.Cohomology.PowerReductionRefinement

/-- The positive uniformizer reductions of the projected Harris system are
lisse, preserve pointwise purity, and give the same Frobenius eigenvalues on
cohomology after extending scalars through the chosen coefficient place. -/
theorem cmHarrisCoefficientLambdaReduction :
    CMHarrisCoefficientLambdaReductionStatement.{wS, wR} D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q ρ existence geometry hRigid U := by
  classical
  intro v ℓ M lam
  dsimp only
  let R := HarrisCoefficientIntegers K ℓ
  let O : Type := CoefficientIntegers lam.1
  let Λ := FiniteCompletion K lam.1
  let factors : FinitePlacesAbove K ℓ → Type := fun t => CoefficientIntegers t.1
  let : Algebra R Λ := harrisCoefficientComponentAlgebra K ℓ lam
  let : Algebra R O := (Pi.evalRingHom factors lam).toAlgebra
  let : IsScalarTower R O Λ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := M.model.hom
  let c := pullback.fst f (Spec.map (CommRingCat.ofHom
    (IsLocalRing.residue (IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime F v))))
  let pr := placeGeometricSpecialToClosedFibre v f
  let f₀ := placeClosedFibreStructure v f
  let s := placeGeometricSpecialToResidueClosure v f
  let L := M.coefficients ⋙ inverseImage c R
  obtain ⟨π, e, hirr, he, hπ⟩ := exists_harrisUniformizerExponent lam
  have hD := cmHarrisCoefficientSystem_powerCokernelSystem D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ ℓ (harrisCoefficientPrime ℓ)
    (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U)
  have hL : IsPowerCokernelSystem (harrisCoefficientPrime ℓ : R) L id :=
    M.powerCokernelSystem_inverseImage hD c
  refine ⟨cmHarrisUniformizerReduction lam π L, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro j x
    obtain ⟨V, hx, eV⟩ := cmHarrisModelUniformizerReduction_locallyFree D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ ℓ (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U) M lam c hirr he hπ j x
    exact ⟨V, Module.finrank K W, hx, eV⟩
  · intro Ω _ _ x j
    exact cmHarrisModelUniformizerReduction_stalk D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ ℓ (harrisCoefficientPrime ℓ)
      (harrisCoefficientPrime_ne_zero ℓ) existence geometry (hRigid U) M lam c hirr he hπ x j
  · intro w
    exact isPointwisePure_factorPowerReduction factors lam f₀ pr s L π he hπ hL Λ w
  · intro dSA dRA dSO dRO j Fj hFj hs
    have hF : Fj = placeGeometricSpecialFrobenius v f j := by
      apply (placeGeometricSpecial_isPullback v f).hom_ext
      · exact hFj.trans (placeGeometricSpecialFrobenius_closed v f j).symm
      · exact hs.trans (placeGeometricSpecialFrobenius_residue v f j).symm
    subst Fj
    intro ι i z
    let : Algebra Λ ℂ := ι.toAlgebra
    have hG : IsPowerCokernelSystem (harrisCoefficientPrime ℓ : R) (L ⋙ inverseImage pr R) id :=
      IsPowerCokernelSystem.map (inverseImage pr R) (fun n G => by
        rw [Functor.map_smul]
        exact congrArg (fun t => (harrisCoefficientPrime ℓ : R) ^ n • t)
          ((inverseImage pr R).map_id G)) hL
    obtain ⟨eH, hH⟩ := @cmHarrisUniformizerCohomologyFrobenius_intertwines
      F K _ _ _ _ v _ f ℓ lam π L dSA dRA dSO dRO _ _ he hπ hG i j
    exact (hasEigenvalue_iteratedBaseChange_iff (F := Λ) eH.toLinearEquiv
      (fun x => congrArg (fun t => t ((1 : O) ⊗ₜ[R] x)) hH) z).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
