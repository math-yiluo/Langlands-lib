import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalRationalCompletion
import Langlands.Cohomology.DiscreteProductModuleSheafCohomologyTransport
import Langlands.Cohomology.TopologicalCohomologyScalarsDirectImage

/-! # Replicated Betti transport on complex Harris levels -/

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
  (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "Xcl(" T ")" => ArtinComparison.complexPoints ((complexOver).obj T)
set_option hygiene false in
local notation "Sh(" T ")" => cmHarrisComplexPoints D C T
set_option hygiene false in
local notation "e(" T ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u T

local instance bettiTransportIndexTopology : TopologicalSpace u.index := ⊥
local instance bettiTransportIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
local instance bettiTransportIndexFinite : Finite u.index := u.finite_index

set_option hygiene false in
local notation "mapX(" b ")" => (schemePointTopCatFunctor ℂ ℂ).map ((complexOver).map b)
set_option hygiene false in
local notation "mapSh(" b ")" => (cmHarrisComplexPointTower D C).map b

/-- The complex level map commutes with the inclusion of each labelled copy. -/
theorem cmHarrisComplexUniformization_copyInclusion {U V : SmallCMLevel D}
    (b : V ⟶ U) (j : u.index) :
    mapSh(b) ≫ copyInclusion (e(U)) j = copyInclusion (e(V)) j ≫ mapX(b) := by
  let _ := schemePointTopology ℂ ((complexOver).obj U) ℂ
  let _ := schemePointTopology ℂ ((complexOver).obj V) ℂ
  ext x
  change (e(U)).symm (j, mapSh(b) x) =
    (e(V)).symm (j, x) ≫ (complexOver).map b
  apply (e(U)).injective
  rw [Homeomorph.apply_symm_apply]
  erw [CMHarrisComplexUniformization.baseChangedHomeomorph_map D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q u b, Homeomorph.apply_symm_apply]
  rfl

variable {U V : SmallCMLevel D} (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "Fbetti(" T ")" => cmHarrisLocalSystem D C ρ T
set_option hygiene false in
local notation "Abetti(" T ")" => replicatedSheaf (X := Xcl(T)) (Y := Sh(T)) (e(T)) K Fbetti(T)
set_option hygiene false in
local notation "Acomp(" T ")" => cmHarrisTopologicalCompletedBettiSheaf D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q T u ρ p l
set_option hygiene false in
local notation "squareOnCopies(" b ")" => cmHarrisComplexUniformization_copyInclusion D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u b

/-- The rational coefficient transport on the complex scheme points is the
quotient transporter on each labelled copy. -/
def cmHarrisTopologicalRationalPushforwardMap (b : V ⟶ U) :
    Abetti(U) ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) mapX(b)).obj Abetti(V) :=
  replicatedSheafPushforwardMap (X := Xcl(V)) (Y := Sh(V)) (X' := Xcl(U)) (Y' := Sh(U))
    (e(V)) (e(U)) K (f := mapX(b)) (g := mapSh(b)) squareOnCopies(b)
    (cmHarrisLocalSystemPushforwardMap D C ρ b)

/-- The corresponding transport on the completed coefficient sheaf. -/
def cmHarrisTopologicalCompletedPushforwardMap (b : V ⟶ U) :
    Acomp(U) ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} S) mapX(b)).obj Acomp(V) :=
  replicatedSheafPushforwardMap (X := Xcl(V)) (Y := Sh(V)) (X' := Xcl(U)) (Y' := Sh(U))
    (e(V)) (e(U)) S (f := mapX(b)) (g := mapSh(b)) squareOnCopies(b)
    (cmHarrisCompletedBettiPushforwardMap D C ρ p l b)

set_option hygiene false in
local notation "aB(" b ")" => cmHarrisTopologicalRationalPushforwardMap D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u ρ b
set_option hygiene false in
local notation "aS(" b ")" => cmHarrisTopologicalCompletedPushforwardMap D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u ρ p l b
set_option hygiene false in
local notation "sB(" T ")" => cmHarrisTopologicalRationalToCompleted D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q T u ρ p l
set_option hygiene false in
local notation "res(" T ")" =>
  Langlands.Sheaf.RestrictScalarsSheaf.functor (X := Xcl(T)) (algebraMap K S)

omit [Module.Finite K W] in
/-- The rational-to-completed morphism commutes with transport on the complex level. -/
theorem cmHarrisTopologicalRationalToCompleted_pushforward (b : V ⟶ U) :
    sB(U) ≫ (res(U)).map aS(b) =
      aB(b) ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} K) mapX(b)).map sB(V) :=
  replicatedSheafScalarMap_pushforward (X := Xcl(V)) (Y := Sh(V)) (X' := Xcl(U)) (Y' := Sh(U))
    (e(V)) (e(U)) K (f := mapX(b)) (g := mapSh(b)) squareOnCopies(b)
    (cmHarrisLocalSystemPushforwardMap D C ρ b) (algebraMap K S)
    (cmHarrisCompletedBettiPushforwardMap D C ρ p l b)
    (cmHarrisRationalBettiSheafToCompleted D C ρ p l V)
    (cmHarrisRationalBettiSheafToCompleted D C ρ p l U)
    (cmHarrisRationalBettiSheafToCompleted_pushforward D C ρ p l b)

set_option hygiene false in
local notation "compCohom(" T "," n ")" => cmHarrisTopologicalRationalCohomologyToCompleted
  D C preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q T u ρ p l n

omit [Module.Finite K W] in
/-- The actual scalar extension of rational Betti cohomology commutes with
transport on the complex level. -/
theorem cmHarrisTopologicalRationalCohomologyToCompleted_pushforward (b : V ⟶ U) (i : ℕ) :
    (ModuleCat.extendScalars (algebraMap K S)).map
        (cohomologyPushforwardMap K mapX(b) i aB(b)) ≫ compCohom(V,i) =
      compCohom(U,i) ≫ cohomologyPushforwardMap S mapX(b) i aS(b) :=
  cohomologyScalarExtensionMap_pushforward (algebraMap K S) mapX(b) i
    aB(b) aS(b) sB(U) sB(V)
    (cmHarrisTopologicalRationalToCompleted_pushforward D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q u ρ p l b)

/-- The cohomology of the replicated rational sheaf is the product of the
Betti cohomology modules at the original quotient. -/
def cmHarrisTopologicalRationalCohomologyProductIso (U : SmallCMLevel D) (i : ℕ) :
    (ordinaryCohomology Xcl(U) K i).obj Abetti(U) ≅
      ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ U i) :=
  replicatedCohomologyProjectionIso (X := Xcl(U)) (Y := Sh(U)) (e(U)) K Fbetti(U) i

set_option hygiene false in
local notation "productIso(" T "," n ")" => cmHarrisTopologicalRationalCohomologyProductIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u ρ T n

omit [Module.Finite K W] in
/-- The canonical product comparison intertwines transport with the original
Betti pullback on each copy. -/
theorem cmHarrisTopologicalRationalCohomologyProductIso_pushforward (b : V ⟶ U) (i : ℕ)
    (x : (ordinaryCohomology Xcl(U) K i).obj Abetti(U)) (j : u.index) :
    (productIso(V,i)).hom (cohomologyPushforwardMap K mapX(b) i aB(b) x) j =
      cohomologyPushforwardMap K mapSh(b) i (cmHarrisLocalSystemPushforwardMap D C ρ b)
        ((productIso(U,i)).hom x j) :=
  replicatedCohomologyProjectionIso_pushforward
    (X := Xcl(V)) (Y := Sh(V)) (X' := Xcl(U)) (Y' := Sh(U))
    (e(V)) K (e(U)) (f := mapX(b)) (g := mapSh(b)) squareOnCopies(b)
    (cmHarrisLocalSystemPushforwardMap D C ρ b) i x j

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
