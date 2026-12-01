import Langlands.Shimura.PEL.HarrisTaylorCMNormalReverse
import Langlands.Shimura.PEL.HarrisTaylorCMLevelTransportLaws

/-! # Reverse transport maps for the inclusion of CM levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Geometry

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

variable {L : Type} [Field L] [NumberField L] [IsCMField L]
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
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "schemes" => cmSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

set_option quotPrecheck false in
local notation "normalTorsor" U:max V:max hVU:max => cmNormalGeometricTorsor_of_dominantCriterion
  D C preservation composition unitCoherence associativity comparison symmetry stability
  square universality dualityNaturality polarizationStability compatibility h htor U V hVU q
  existence geometry (hRigid U) DominantUnramifiedEtaleProof.dominantUnramifiedEtale

variable {K : Type} [Field K] [NumberField K] (p : Global.FinitePlace ℚ)

local notation "Rcoeff" => HarrisCoefficientIntegers K p

variable [Module.Finite ℚ A]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "ℓ" => harrisCoefficientPrime p
local notation "hℓ" => harrisCoefficientPrime_ne_zero p
local notation "coeffLevel" U:max k:max => cmHarrisCoefficientLevel D ρ p U ℓ hℓ k
local notation "standardDatum" => cmHarrisTransportDatum D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ
local notation "transportMap" => cmHarrisTransportSheafMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q existence geometry hRigid p ρ
local notation "system" U:max => cmHarrisCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p ℓ hℓ existence geometry
  (hRigid U)

/-- The reverse transport map for the inclusion `V ≤ U` with exponent `e`, at stage `k`: from the
stage-`k` coefficient sheaf of `V` to the restriction along `φ` of the stage-`k` coefficient
sheaf of `U`, induced by the reduction of the lattice inclusion `ℒ_V ⊆ ℒ_U`. -/
def cmHarrisReverseSheafMap {V U : SmallCMLevel D} (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    (φ : (schemes).obj V ⟶ (schemes).obj U) (hφ : φ = (schemes).map (smallCMInclusion D hVU))
    [Etale φ] :
    (system V).obj (op k) ⟶
      (EtalePullback.restriction φ (ModuleCat.{0} Rcoeff)).obj ((system U).obj (op k)) :=
  haveI := cmScaledTransportLevel_normal D p ρ (cmScaledInclusion D ρ p hVU s e he) k k
  (standardDatum (cmScaledInclusion D ρ p hVU s e he) (le_refl k) φ hφ).reverseMap
    (normalTorsor U (coeffLevel U k) (cmHarrisCoefficientLevel_le D ρ p U ℓ hℓ k)).property
    (cmHarrisTorsionInclusionHom D ρ p hVU k
      (cmScaledTransportLevel D p ρ (cmScaledInclusion D ρ p hVU s e he) k k)
      (cmScaledTransportLevel_le_coeff D p ρ (cmScaledInclusion D ρ p hVU s e he) k k)
      (cmScaledTransportLevel_conj D p ρ (cmScaledInclusion D ρ p hVU s e he) k k))

/-- The transport map of the inclusion with exponent `e`, followed by the reverse map, is
`ℓ ^ e`. -/
theorem cmHarrisTransportSheafMap_reverse {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    (φ : (schemes).obj V ⟶ (schemes).obj U) (hφ : φ = (schemes).map (smallCMInclusion D hVU))
    [Etale φ] :
    transportMap (cmScaledInclusion D ρ p hVU s e he) (le_refl k) φ hφ ≫
        cmHarrisReverseSheafMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid p ρ hVU s e he
          k φ hφ = (ℓ ^ e) • 𝟙 _ := by
  have := cmScaledTransportLevel_normal D p ρ (cmScaledInclusion D ρ p hVU s e he) k k
  exact EtaleTransportDatum.sheafMap_reverseMap _ _ _ _ _
    (cmHarrisTorsionTransport_comp_inclusion D ρ p hVU s e he k)

/-- The reverse map followed by the transport map of the inclusion with exponent `e` is
`ℓ ^ e`. -/
theorem cmHarrisReverseSheafMap_transport {V U : SmallCMLevel D}
    (hVU : V.obj.subgroup ≤ U.obj.subgroup)
    (s e : ℕ) (he : CMHarrisLatticeScaled D ρ p (smallCMInclusion D hVU) e) (k : ℕ)
    (φ : (schemes).obj V ⟶ (schemes).obj U) (hφ : φ = (schemes).map (smallCMInclusion D hVU))
    [Etale φ] :
    cmHarrisReverseSheafMap D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q existence geometry hRigid p ρ hVU s e he
          k φ hφ ≫
        transportMap (cmScaledInclusion D ρ p hVU s e he) (le_refl k) φ hφ = (ℓ ^ e) • 𝟙 _ := by
  have := cmScaledTransportLevel_normal D p ρ (cmScaledInclusion D ρ p hVU s e he) k k
  exact EtaleTransportDatum.reverseMap_sheafMap _ _ _ _ _
    (cmHarrisTorsionInclusion_comp_transport D ρ p hVU s e he k)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
