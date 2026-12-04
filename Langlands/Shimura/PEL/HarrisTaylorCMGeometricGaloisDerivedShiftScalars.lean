import Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisDerivedShiftMaps

/-! # Scalar composites of derived Galois shifts -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram
open scoped CategoryTheory.Prod

-- Evaluate a scalar composite after applying an additive functor.
private theorem cmGaloisMapPowSMul {B C : Type*} [Category B] [Category C]
    [Preadditive B] [Preadditive C] (L : B ⥤ C) [L.Additive]
    {X Y : B} {f : X ⟶ Y} {g₀ : Y ⟶ X}
    {a : L.obj X ⟶ L.obj Y} {b : L.obj Y ⟶ L.obj X}
    (m k : ℕ) (ha : a = L.map f) (hb : b = L.map g₀)
    (h : f ≫ g₀ = powSMul m k X) :
    a ≫ b = powSMul m k (L.obj X) := by
  rw [ha, hb, ← L.map_comp, h, map_powSMul]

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

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)

local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D)

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

open EtaleDerivedSections EtaleDerivedGlobalPullback

variable [HasDerivedCategory.{wS}
    (ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

local notation "RD" => EtaleDerivedSectionsPlus.derivedSections
  ((geometricSchemes).obj U) Rcoeff
local notation "derivedAction" => cmHarrisGeometricGaloisDerivedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local notation "derivedShiftedAction" => cmHarrisGeometricGaloisDerivedShiftedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local notation "derivedInclusion" => cmHarrisGeometricGaloisDerivedShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "derivedReduction" => cmHarrisGeometricGaloisDerivedShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local instance : (RD).Additive := by
  dsimp only [EtaleDerivedSectionsPlus.derivedSections, DerivedPlus.derivedComplex]
  infer_instance

/-- The composite on the original derived action system is multiplication by `m^k`. -/
theorem cmHarrisGeometricGaloisDerivedShiftInclusion_reduction (k : ℕ) :
    derivedInclusion k ≫ derivedReduction k = powSMul m k derivedAction := by
  apply NatTrans.ext
  funext r
  apply Action.Hom.ext
  exact cmGaloisMapPowSMul (RD) m k
    (cmHarrisGeometricGaloisDerivedShiftInclusion_app_hom
      D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k r)
    (cmHarrisGeometricGaloisDerivedShiftReduction_app_hom
      D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k r)
    (NatTrans.congr_app
      (cmHarrisGeometricCoefficientShiftInclusion_reduction
        D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k) r)

/-- The reverse composite is the same scalar power on the shifted derived action system. -/
theorem cmHarrisGeometricGaloisDerivedShiftReduction_inclusion (k : ℕ) :
    derivedReduction k ≫ derivedInclusion k =
      powSMul m k (derivedShiftedAction k) := by
  apply NatTrans.ext
  funext r
  apply Action.Hom.ext
  exact cmGaloisMapPowSMul (RD) m k
    (cmHarrisGeometricGaloisDerivedShiftReduction_app_hom
      D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k r)
    (cmHarrisGeometricGaloisDerivedShiftInclusion_app_hom
      D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k r)
    (NatTrans.congr_app
      (cmHarrisGeometricCoefficientShiftReduction_inclusion
        D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k) r)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
