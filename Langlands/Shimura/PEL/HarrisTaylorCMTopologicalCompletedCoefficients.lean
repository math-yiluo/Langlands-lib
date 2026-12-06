import Langlands.Shimura.PEL.HarrisTaylorCMBettiCompletedSheaf
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalIntegralSections
import Langlands.Shimura.Unitary.HarrisArchimedeanLocalConnected
import Langlands.Cohomology.DiscreteProductModuleSheaf

/-! # Completed Betti coefficients on complex Harris levels -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open Langlands.Cohomology.DiscreteProductModuleSheaf Langlands.Cohomology.TopologicalDerivedSections
open Langlands.Global AdelicFunctoriality
open scoped TensorProduct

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
    (harrisCMSection E (algebraMap L F) τ₀)) [Module.Finite ℚ A]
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
  (U : SmallCMLevel D)
  (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints ((cmHarrisComplexOverTower D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding).obj U)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p


variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "componentMap" => harrisCoefficientComponentMap K p l
set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "e" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u U
set_option hygiene false in
local notation "Aint" => cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u
set_option hygiene false in
local notation "V(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U u O j
set_option hygiene false in
local notation "CS(" O "," j ")" => cmHarrisCompletedBettiLocalSections D C ρ p U l V(O,j)

private local instance : TopologicalSpace u.index := ⊥
private local instance : DiscreteTopology u.index := ⟨rfl⟩
private local instance : Finite u.index := u.finite_index
private local instance : Algebra R S := harrisCoefficientComponentAlgebra K p l
local instance : LocallyConnectedSpace C.Domain :=
  Langlands.Shimura.CentralSimpleUnitaryData.locallyConnectedSpace_harrisDomain D C

/-- The completed Betti sheaf on the complex scheme points, copied to each
component indexed by the complex uniformization. -/
def cmHarrisTopologicalCompletedBettiSheaf : TopCat.Sheaf (ModuleCat.{0} S) Xcl :=
  replicatedSheaf (X := Xcl) (Y := Sh) e S (cmHarrisCompletedBettiSheaf D C ρ p U l)

set_option hygiene false in
local notation "Acomp" => cmHarrisTopologicalCompletedBettiSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p l
set_option hygiene false in
local notation "IntIso(" O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "compIso(" O ")" => replicatedSheafSectionsIso (X := Xcl) (Y := Sh)
  e S (cmHarrisCompletedBettiSheaf D C ρ p U l) O
set_option hygiene false in
local notation "Res" => ModuleCat.restrictScalars componentMap
set_option hygiene false in
local notation "componentValue(" O "," j ")" => cmHarrisIntegralBettiToCompleted D C ρ p U l V(O,j)

private def integralToCompletedSections (O : Opens Xcl) :
    (Aint).obj.obj (op O) ⟶ (Res).obj ((Acomp).obj.obj (op O)) := by
  let M := ModuleCat.of S (∀ j : u.index, CS(O,j))
  letI : Module R (∀ j : u.index, CS(O,j)) := Module.compHom _ componentMap
  let b : (Aint).obj.obj (op O) ⟶ (Res).obj M :=
    ModuleCat.ofHom
      { toFun s j := componentValue(O,j) ((IntIso(O)).hom s j)
        map_add' s t := by
          funext j
          change componentValue(O,j) ((IntIso(O)).hom (s + t) j) =
            componentValue(O,j) ((IntIso(O)).hom s j) + componentValue(O,j) ((IntIso(O)).hom t j)
          rw [map_add]
          exact (componentValue(O,j)).map_add _ _
        map_smul' r s := by
          funext j
          change componentValue(O,j) ((IntIso(O)).hom (r • s) j) =
            componentMap r • componentValue(O,j) ((IntIso(O)).hom s j)
          rw [map_smul]
          exact (componentValue(O,j)).map_smul r _ }
  exact b ≫ (Res).map (compIso(O)).inv

set_option hygiene false in
local notation "compMap(" O ")" => integralToCompletedSections D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l O

private theorem integralToCompletedSections_component (O : Opens Xcl)
    (s : (Aint).obj.obj (op O)) (j : u.index) :
    (compIso(O)).hom (compMap(O) s) j = componentValue(O,j) ((IntIso(O)).hom s j) :=
  congrFun (ConcreteCategory.congr_hom (compIso(O)).inv_hom_id _) j

/-- The coefficient component map on the integral topological sheaf,
using the integral Betti frames on the copies of the quotient. -/
def cmHarrisTopologicalIntegralToCompleted :
    Aint ⟶ (Langlands.Sheaf.RestrictScalarsSheaf.functor componentMap).obj Acomp where
  hom :=
    { app O := compMap(O.unop)
      naturality := by
        intro O O' f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        apply (compIso(O'.unop)).toLinearEquiv.injective
        funext j
        let b := f.unop.le
        change (compIso(O'.unop)).hom (compMap(O'.unop) ((Aint).obj.map f s)) j =
          (compIso(O'.unop)).hom ((Acomp).obj.map f (compMap(O.unop) s)) j
        let B := cmHarrisCompletedBettiSheaf D C ρ p U l
        let inc := cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u b j
        have hres : (compIso(O'.unop)).hom ((Acomp).obj.map f (compMap(O.unop) s)) j =
            B.obj.map (homOfLE inc).op ((compIso(O.unop)).hom (compMap(O.unop) s) j) :=
          replicatedSheafSectionsIso_restrict e S B f.unop (compMap(O.unop) s) j
        rw [hres, integralToCompletedSections_component, integralToCompletedSections_component]
        have hr := cmHarrisTopologicalIntegralSectionsIso_restrict D C preservation composition
          unitCoherence associativity comparison symmetry stability square universality
          dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry
          hRigid u b s j
        change (IntIso(O'.unop)).hom ((Aint).obj.map f s) j = _ at hr
        rw [hr]
        rfl }

/-- On each quotient copy the map on sections is the pointwise projection
from the integral Betti frame into the completed frame. -/
theorem cmHarrisTopologicalIntegralToCompleted_component (O : Opens Xcl)
    (s : (Aint).obj.obj (op O)) (j : u.index) :
    (compIso(O)).hom
        ((cmHarrisTopologicalIntegralToCompleted D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l).hom.app
            (op O) s) j =
      componentValue(O,j) ((IntIso(O)).hom s j) :=
  integralToCompletedSections_component D C preservation composition unitCoherence associativity
    comparison symmetry stability square universality dualityNaturality polarizationStability
    compatibility h htor q U u ρ p existence geometry hRigid l O s j

/-- The canonical scalar-extension map on ordinary cohomology induced by
the coefficient component map on the integral topological sheaf. -/
def cmHarrisTopologicalIntegralCohomologyToCompleted (i : ℕ) :
    (ModuleCat.extendScalars componentMap).obj ((ordinaryCohomology Xcl R i).obj Aint) ⟶
      (ordinaryCohomology Xcl S i).obj Acomp :=
  cohomologyScalarExtensionMap componentMap Xcl i
    (cmHarrisTopologicalIntegralToCompleted D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U u ρ p existence geometry hRigid l)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
