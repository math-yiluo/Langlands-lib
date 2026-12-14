import Langlands.ClassFieldTheory.Global.LocalUnitPowers
import Langlands.Geometry.EtaleSmoothProperPurityProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularIsolation
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientPurityProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCoefficientLambdaProof
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelFrobeniusProof
import Langlands.Shimura.PEL.HarrisKottwitzCoefficientModel
import Langlands.Shimura.PEL.HarrisKottwitzClosedFibreMaps
import Langlands.Shimura.PEL.HarrisKottwitzLefschetzResidueFields
import WeilConjectures.CategoryTheory.GrothendieckAbelian.HasDerivedCategory

/-! # Purity of the Harris CM level cohomology -/

noncomputable section

universe u v w wS wR

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open NumberField IsDedekindDomain IsLocalRing _root_.Algebra
open Langlands.AbelianScheme Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.GaloisRepresentation (LocalResidueClosure
  residueCharacteristic residueCharacteristic_eq_of_natCast_mem)
open EtaleDerivedSections EtaleSmoothProperPurity

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open HarrisPolarizedWeilLevel HarrisKottwitz

/-- A Grothendieck abelian category with small homs has a derived category at each
hom universe, by lifting the homs of its derived category with small homs. -/
@[implicit_reducible]
private def derivedCategoryAt (B : Type u) [Category.{v} B] [Abelian B]
    [IsGrothendieckAbelian.{0} B] : HasDerivedCategory.{w} B := by
  letI : HasDerivedCategory.{0} B := HasDerivedCategory.ofIsGrothendieckAbelian B
  let e : DerivedCategory.{0} B ≌ ULiftHom.{w} (DerivedCategory.{0} B) := ULiftHom.equiv
  exact {
    L := DerivedCategory.Q ⋙ e.functor
    hL := Functor.IsLocalization.of_equivalence_target DerivedCategory.Q _ _ e (Iso.refl _) }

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

/-- Pointwise purity and smooth proper purity give the level weight via the two
Frobenius eigenvalue comparisons. -/
theorem cmHarrisLambdaLevelFrobeniusPurity :
    CMHarrisLambdaLevelFrobeniusPurityStatement.{wS, wR}
      D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality polarizationStability
      compatibility h htor q ρ existence geometry hRigid U := by
  intro hdiv _ w hw
  classical
  have pointwisePurity := cmHarrisCoefficientPointwisePurity
    D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U
  have lambdaReduction := cmHarrisCoefficientLambdaReduction.{wS, wR}
    D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U
  have specialization := cmHarrisLevelFrobeniusSpecialization.{wS, wR}
    D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q ρ existence geometry hRigid U
  obtain ⟨badPlaces, hModel⟩ := exists_cmHarrisCoefficientModel D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q ρ existence geometry U (hRigid U)
  refine ⟨badPlaces.image residueCharacteristic, ?_⟩
  intro p₀ _ hp₀ _ θ ℓ _ _ lam hℓ
  have hp : rationalPrimePlace p₀ ∉ badPlaces := by
    intro hp
    exact hp₀ (Finset.mem_image.mpr ⟨rationalPrimePlace p₀, hp,
      residueCharacteristic_eq_of_natCast_mem (Fact.out : p₀.Prime)
        (natCast_mem_rationalPrimePlace p₀)⟩)
  let vAbove := harrisPlace p₀ θ ((harrisCMSection E (algebraMap L F) τ₀) C.distinguished)
  let v := vAbove.1
  let : v.asIdeal.LiesOver (rationalPrimePlace p₀).asIdeal := vAbove.2
  obtain ⟨M⟩ := hModel (rationalPrimePlace p₀) hp vAbove ℓ hℓ
  let f := M.model.hom
  let k := ResidueField (HeightOneSpectrum.valuationSubringAtPrime F v)
  let := placeClosedResidueAlgebra v
  let := placeClosedResidue_isAlgClosure v
  let : Smooth f := M.smooth
  let : IsProper f := M.proper
  let := placeClosedFibre_smooth v f
  let := placeClosedFibre_proper v f
  let : HasDerivedCategory.{wS}
      (ModuleSheaf (placeGeometricSpecialFibre v f) (HarrisCoefficientIntegers K ℓ)) :=
    derivedCategoryAt _
  let : HasDerivedCategory.{wS}
      (ModuleSheaf (placeGeometricSpecialFibre v f) (CoefficientIntegers lam.1)) :=
    derivedCategoryAt _
  let : HasDerivedCategory.{wR} (ModuleCat.{0} (CoefficientIntegers lam.1)) :=
    derivedCategoryAt _
  obtain ⟨Llam, hlisse, hPointwise, hEigen⟩ := lambdaReduction v ℓ M lam
  let F₁ := placeGeometricSpecialFrobenius v f 1
  have hClosed := placeGeometricSpecialFrobenius_closed v f 1
  have hResidue := placeGeometricSpecialFrobenius_residue v f 1
  intro ι i z hz
  have hSpecial := (specialization hdiv v ℓ M lam ι i z).mp hz
  have hLocal := (hEigen 1 F₁ hClosed hResidue ι i z).mpr hSpecial
  let : CharZero (FiniteCompletion K lam.1) :=
    Algebra.charZero_of_charZero K (FiniteCompletion K lam.1)
  let : CharZero (CoefficientIntegers lam.1) :=
    (algebraMap (CoefficientIntegers lam.1) (FiniteCompletion K lam.1)).charZero
  let : IsAdicComplete (maximalIdeal (CoefficientIntegers lam.1)) (CoefficientIntegers lam.1) :=
    Langlands.ClassFieldTheory.Global.isAdicComplete_adicCompletionIntegers lam.1
  have hPure := smoothProperLisseSystemPurity.{0, wS, wR}
    k (LocalResidueClosure v) (placeClosedFibre v f)
    (placeGeometricSpecialFibre v f) (placeClosedFibreStructure v f)
    (placeGeometricSpecialToClosedFibre v f) (placeGeometricSpecialToResidueClosure v f)
    (placeGeometricSpecial_isPullback v f) (CoefficientIntegers lam.1) (FiniteCompletion K lam.1)
    (coefficientResidueField_ringChar_ne v lam hℓ) Llam w hlisse
    (hPointwise w (pointwisePurity w hw v ℓ M lam)) 1 Nat.one_pos F₁ hClosed hResidue ι i z hLocal
  have hk : Nat.card k = Ideal.absNorm v.asIdeal := placeResidueField_card v
  simpa only [pow_one, hk] using hPure

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
