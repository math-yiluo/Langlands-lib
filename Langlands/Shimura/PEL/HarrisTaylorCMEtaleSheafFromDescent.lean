import Langlands.Shimura.PEL.HarrisTaylorCMCompactGluedClass
import Langlands.Shimura.PEL.HarrisTaylorCMEtaleSheafComponentReduction
import Langlands.Shimura.PEL.HarrisTaylorCMConnectedEtaleSeparation

/-! # Harris CM étale descent from effective polarized descent and rational Hom descent -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme
open GroupScheme.Tate (Index)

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
  (P : Prerequisites.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

local notation "Bases" => AdmissibleCMBaseCategory D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
local notation "tower" => unpointedClassTower D C P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability P.square P.universality compatibility h htor
local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

variable (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0})
  (GH : ConnectedEtaleRationalHomDescentStatement.{0})
  (hEffect : PolarizedAbelianSchemeEtaleDescentStatement.{0})

open CompactTateCMDescentFamily

set_option maxHeartbeats 4800000 in
/-- A matching family has an amalgamation in the original unpointed class
presheaf on connected admissible tests. -/
def cmConnectedEtale_amalgamation {S : Bases} {K : Type} {W : K → Bases}
    (U : SmallCMLevel D) (g : ∀ i, W i ⟶ S)
    (het : ∀ i, Etale (g i).hom.left)
    (hcov : ∀ x : S.obj.left, ∃ (i : K) (y : (W i).obj.left), (g i).hom.left y = x)
    (v : ∀ i, (tower (W i)).obj U.obj)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U.obj) g v) :
    {w : (tower S).obj U.obj // ∀ i, (pull (g i)).app U.obj w = v i} := by
  let M := CompactTateCMDescentFamily.ofClasses D C P compatibility h htor v
  let hRigid : rigidity U.obj := cmSmallLevelRigidity D C P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
    compatibility h htor U.obj U.property
  let R := descendPolarization D C P compatibility h htor dualityNaturality
    polarizationStability M g hv G0 hRigid het hcov hEffect
  let ρ := PolarizedCoverDescent.descendAction D C P compatibility h htor dualityNaturality
    polarizationStability g hv G0 hRigid het R GH hcov
  let s := Classical.arbitrary (HarrisGeometricPoint S.obj.left)
  exact ⟨PolarizedCoverDescent.gluedClass D C P compatibility h htor dualityNaturality
    polarizationStability g hv G0 hRigid het hcov R ρ.val ρ.property s,
    PolarizedCoverDescent.gluedClass_restrict D C P compatibility h htor dualityNaturality
      polarizationStability g hv G0 hRigid het hcov R ρ.val ρ.property s⟩

include G0 GH hEffect

set_option maxHeartbeats 4800000 in
/-- Étale descent on connected admissible bases follows from the polarized
and rational Hom descent results and geometric Hom faithfulness. -/
theorem cmConnectedEtaleSheaf_of_descent :
    CMConnectedEtaleSheafStatement D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality polarizationStability compatibility h htor := by
  intro U S K W g het hcov
  rw [Presieve.isSheafFor_arrows_iff]
  intro v hv
  let w := cmConnectedEtale_amalgamation D C P compatibility h htor dualityNaturality
    polarizationStability G0 GH hEffect U g het hcov v hv
  have hsep := cmConnectedEtale_separated D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality polarizationStability compatibility h htor G0 GH U S K W g het hcov
  refine ⟨w.val, w.property, fun t ht => hsep.ext ?_⟩
  rintro V f ⟨i⟩
  exact (ht i).trans (w.property i).symm

/-- Étale descent for the original componentwise normalized small-level
presheaf follows by the reduction to connected admissible bases. -/
theorem cmSmallLevelEtaleSheaf_of_descent :
    CMSmallLevelEtaleSheafStatement D C P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality
      dualityNaturality polarizationStability compatibility h htor :=
  cmSmallLevelEtaleSheafStatement_of_connected D C P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability P.square P.universality
    dualityNaturality polarizationStability compatibility h htor
    (cmConnectedEtaleSheaf_of_descent D C P compatibility h htor dualityNaturality
      polarizationStability G0 GH hEffect)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
