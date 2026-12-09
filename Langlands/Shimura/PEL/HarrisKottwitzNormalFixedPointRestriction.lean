import Langlands.Shimura.PEL.HarrisKottwitzNormalLefschetzFormula
import Langlands.Shimura.PEL.HarrisKottwitzPlaceFixedPointRefinement
import Langlands.Shimura.PEL.HarrisKottwitzUniformizerLocalComparison

/-! # The place-model form of the normal Harris Lefschetz fixed-point sum -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain IsLocalRing _root_.Algebra Langlands.AbelianScheme
open HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry Langlands.Global AdelicFunctoriality
open Langlands.Shimura.DecompositionGroupAction Langlands.GaloisRepresentation
open Langlands.Cohomology Langlands.Cohomology.EtaleSmoothProperInertia
open EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback EtaleGeometricDiagram
open EtaleTorsorTrace EtaleFrobeniusCorrespondenceLefschetz EtaleCorrespondenceCoefficientRefinement
open Langlands.Shimura.PEL.HarrisKottwitz
open Langlands.Shimura.SmallLevelGaloisTower

set_option autoImplicit false
set_option hygiene false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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
  (q : CMRepresentabilityStatement D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor)
  (v : Global.FinitePlace F) [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (ℓ : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "levelOver" U:max => (representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen).obj U
local notation "Rcoeff" => HarrisCoefficientIntegers K ℓ
local notation "m" => harrisCoefficientPrime ℓ
local notation "hm" => harrisCoefficientPrime_ne_zero ℓ
local notation "systemAt" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ ℓ m hm existence geometry
  (hRigid U)
local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U V : SmallCMLevel D) (hVU : V.obj.subgroup ≤ U.obj.subgroup)
  [(V.obj.subgroup.subgroupOf U.obj.subgroup).Normal]
  (e : ℕ) (he : CMHarrisLatticeScaled D ρ ℓ (smallCMInclusion D hVU) e)
  (MU : CMHarrisCoefficientModel v (levelOver U) (systemAt U))
  (MV : CMHarrisCoefficientModel v (levelOver V) (systemAt V))
  (Ψ : MV.model.left ⟶ MU.model.left) [Etale Ψ] [IsFinite Ψ]
  (hΨ : Ψ ≫ MU.model.hom = MV.model.hom)
  (hΨg : MV.genericInclusion ≫ Ψ =
    (schemes).map (smallCMInclusion D hVU) ≫ MU.genericInclusion)
  (φ : SmallCMResidualGroup D U V → (MV.model.left ⟶ MV.model.left))
  (hφ : ∀ γ, φ γ ≫ Ψ = Ψ)
  (hjφ : ∀ g : U.obj.subgroup, MV.genericInclusion ≫ φ (QuotientGroup.mk g) =
    (schemes).map (smallCMNormalInverseArrow D U V hVU g) ≫ MV.genericInclusion)
  {s t : ℕ} (f : (⟨V, s⟩ : CMScaledLevel D ρ ℓ) ⟶ ⟨U, t⟩)
  (Φ : MV.model.left ⟶ MU.model.left)
  (hΦ : Φ ≫ MU.model.hom = MV.model.hom)
  (hΦg : MV.genericInclusion ≫ Φ = (schemes).map f.hom ≫ MU.genericInclusion)

attribute [local instance] CMHarrisCoefficientModel.smooth

/-- The coefficient of the model correspondence is the scaled transporter
followed by the weighted reverse map of the normal cover. -/
def cmHarrisNormalLefschetzModelCoefficient :
    MU.coefficients ⋙ inverseImage Φ Rcoeff ⟶ MU.coefficients ⋙ inverseImage Ψ Rcoeff :=
  cmHarrisModelTransporterCoefficientNatTrans D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
      hRigid f MV MU Φ hΦg ≫
    cmHarrisModelWeightedReverseNatTrans D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q v ρ ℓ existence geometry
      hRigid U V hVU e he MU MV Ψ hΨg

variable (lam : FinitePlacesAbove K ℓ)

attribute [local instance] harrisCoefficientComponentAlgebra

/-- The normal Lefschetz fixed-point sum can be computed by reducing the model
coefficient at the uniformizer and then restricting it to the special fibre. -/
theorem cmHarrisNormalLefschetzFixedPointSum_eq_placeModelFixedPointSum
    (π : CoefficientIntegers lam.1) (j : ℕ) :
    cmHarrisNormalLefschetzFixedPointSum D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU e he MU MV Ψ hΨ hΨg φ hφ
        hjφ f Φ hΦ hΦg lam π j =
      placeModelFixedPointSum v MU.model.hom MV.model.hom Ψ Φ hΨ hΦ
        (FiniteCompletion K lam.1)
        (cmHarrisUniformizerCorrespondenceCoefficient lam π Ψ Φ
          (cmHarrisNormalLefschetzModelCoefficient D C preservation composition unitCoherence
            associativity comparison symmetry stability square universality dualityNaturality
            polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU
            e he MU MV Ψ hΨg f Φ hΦg)) j := by
  exact (cmHarrisUniformizerFixedPointSum_eq_of_restriction lam π (FiniteCompletion K lam.1)
    (placeClosedFibreMap_fst v MU.model.hom MV.model.hom Ψ hΨ)
    (placeClosedFibreMap_fst v MU.model.hom MV.model.hom Φ hΦ)
    (placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Ψ hΨ)
    (placeGeometricSpecialFibreMap_closed v MU.model.hom MV.model.hom Φ hΦ)
    (placeGeometricSpecialToResidueClosure v MU.model.hom)
    (placeClosedFibreStructure v MU.model.hom) j
    (placeGeometricSpecialFrobenius_closed v MU.model.hom j) MU.coefficients
    (cmHarrisNormalLefschetzModelCoefficient D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q v ρ ℓ existence geometry hRigid U V hVU
      e he MU MV Ψ hΨg f Φ hΦg)).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
