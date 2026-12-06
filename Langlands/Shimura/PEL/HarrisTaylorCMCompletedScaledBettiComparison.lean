import Langlands.Shimura.PEL.HarrisTaylorCMScaledIntegralCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMScaledBettiComparison
import Langlands.Shimura.PEL.HarrisTaylorCMCompletedCohomologyComparison
import Langlands.Shimura.PEL.HarrisTaylorCMTopologicalBettiTransport
import Langlands.Cohomology.TopologicalCohomologyTransportScalars

/-! # Completed Betti comparison on scaled Harris levels -/

noncomputable section

universe wS wT wR uB vB

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.AlgebraicGeometry
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleGeometricDiagram ArtinComparison TopologicalDerivedSections
open Langlands.AlgebraicGeometry.PointTopology Langlands.Global AdelicFunctoriality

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
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (p : Global.FinitePlace ℚ)
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "φ" => u.embedding

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "J" => (CMScaledLevel D ρ p)ᵒᵖ
set_option hygiene false in
local notation "level(" x ")" => (x).unop.level

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

variable (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : ∀ U : SmallCMLevel D, CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

set_option hygiene false in
local notation "complexCoefficients" => cmHarrisScaledComplexCoefficientDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ p ρ existence geometry hRigid

set_option hygiene false in
local notation "complexBaseOver" => (cmScaledLevelForget D p ρ ⋙ complexOver).op
set_option hygiene false in
local notation "Xcl(" Z ")" => complexPoints ((complexOver).obj level(Z))
set_option hygiene false in
local notation "H(" Z "," i ")" => ordinaryCohomology Xcl(Z) R i
set_option hygiene false in
local notation "pointsMap(" a ")" => (schemePointTopCatFunctor ℂ ℂ).map
  ((complexBaseOver).map a).unop

set_option hygiene false in
local notation "topSystem(" Z ")" => cmHarrisComplexTopologicalCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ level(Z) ρ p
  existence geometry (hRigid level(Z))
set_option hygiene false in
local notation "integralPullback(" a ")" =>
  cmHarrisScaledIntegralCoefficientPullback D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ u existence geometry hRigid a

/-- The transporter map on integral topological coefficients, in the
direct-image convention. -/
def cmHarrisScaledIntegralCoefficientPushforward {Z Z' : J} (a : Z ⟶ Z') :
    limit topSystem(Z) ⟶ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) pointsMap(a)).obj
      (limit topSystem(Z')) :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) pointsMap(a)).homEquiv
    _ _ integralPullback(a)

set_option hygiene false in
local notation "aI(" a ")" => cmHarrisScaledIntegralCoefficientPushforward D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q p ρ u existence geometry hRigid a
set_option hygiene false in
local notation "smallArrow(" a ")" => CMScaledLevel.Hom.hom (a).unop
set_option hygiene false in
local notation "power(" Z "," Z' ")" =>
  harrisCoefficientPrime p ^ ((Z).unop.scale - (Z').unop.scale)

variable (l : FinitePlacesAbove K p)

set_option hygiene false in
local notation "S" => FiniteCompletion K l.1
set_option hygiene false in
local notation "componentMap" => harrisCoefficientComponentMap K p l
set_option hygiene false in
local notation "ExtR" => ModuleCat.extendScalars componentMap
set_option hygiene false in
local notation "ExtK" => ModuleCat.extendScalars (algebraMap K S)
set_option hygiene false in
local notation "aS(" a ")" => cmHarrisTopologicalCompletedPushforwardMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u ρ p l smallArrow(a)
set_option hygiene false in
local notation "aB(" a ")" => cmHarrisTopologicalRationalPushforwardMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u ρ smallArrow(a)
set_option hygiene false in
local notation "sI(" Z ")" => cmHarrisTopologicalIntegralToCompleted D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q level(Z) u ρ p existence geometry (hRigid level(Z)) l
set_option hygiene false in
local notation "res(" Z ")" =>
  Langlands.Sheaf.RestrictScalarsSheaf.functor (X := Xcl(Z)) componentMap

/-- Compatibility of the integral topological transporter with the scaled
transport on the completed Betti coefficient sheaf. -/
def CMHarrisIntegralCoefficientScalarTransportStatement : Prop :=
  ∀ {Z Z' : J} (a : Z ⟶ Z'),
    sI(Z) ≫ (res(Z)).map (power(Z,Z') • aS(a)) =
      aI(a) ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} R) pointsMap(a)).map sI(Z')

variable (hunit : ∀ U : SmallCMLevel D, UnitIsIso ((complexOver).obj U) R)
  (hacyclic : ∀ U : SmallCMLevel D, HasAcyclicInverseImage ((complexOver).obj U) R)
  [hs : ∀ U : SmallCMLevel D, HasDerivedCategory.{wT}
    (EtaleDerivedSections.ModuleSheaf ((complexOver).obj U).left R)]
  [HasDerivedCategory.{wR} (ModuleCat.{0} R)]
  (hCompat : CMHarrisIntegralCoefficientScalarTransportStatement D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ u existence geometry hRigid l)

set_option hygiene false in
local notation "IF(" i ")" => cmHarrisScaledIntegralCohomology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i
set_option hygiene false in
local notation "FBetti(" i ")" => cmHarrisBettiComponentLevelCohomology D C ρ u.index i
set_option hygiene false in
local notation "scaledBetti(" i ")" => cmScaledPresheaf D ρ p S (FBetti(i) ⋙ ExtK)
set_option hygiene false in
local notation "eI(" Z "," i ")" => cmHarrisTopologicalIntegralCohomologyCompletedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) u ρ p existence geometry
  (hRigid level(Z)) l i
set_option hygiene false in
local notation "eB(" Z "," i ")" => cmHarrisTopologicalRationalCohomologyCompletedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q level(Z) u ρ p existence geometry
  (hRigid level(Z)) l i
set_option hygiene false in
local notation "eP(" Z "," i ")" => cmHarrisTopologicalRationalCohomologyProductIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u ρ level(Z) i

set_option hygiene false in
local notation "rationalPull(" a "," i ")" =>
  cohomologyPushforwardMap K pointsMap(a) i aB(a)
set_option hygiene false in
local notation "completedPull(" a "," i ")" =>
  cohomologyPushforwardMap S pointsMap(a) i aS(a)

include hCompat in
private theorem integralCohomologyScalarSquare {Z Z' : J} (a : Z ⟶ Z') (i : ℕ) :
    (ExtR).map ((IF(i)).map a) ≫ (eI(Z',i)).hom =
      (eI(Z,i)).hom ≫ (power(Z,Z') • completedPull(a,i)) := by
  let c := integralPullback(a)
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} R) pointsMap(a)
  have hc : cohomologyPushforwardMap R pointsMap(a) i aI(a) =
      cohomologyPullbackMap R pointsMap(a) i c := by
    change cohomologyPullbackMap R pointsMap(a) i ((adj.homEquiv _ _).symm ((adj.homEquiv _ _) c)) = _
    rw [Equiv.symm_apply_apply]
  have he := cohomologyScalarExtensionMap_pushforward componentMap pointsMap(a) i
    aI(a) (power(Z,Z') • aS(a)) sI(Z) sI(Z') (hCompat a)
  rw [hc, cohomologyPushforwardMap_nsmul] at he
  exact he

private def componentBettiMap {U V : SmallCMLevel D} (b : V ⟶ U) (i : ℕ) :
    ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ U i) ⟶
      ModuleCat.of K (u.index → cmHarrisBettiCohomology D C ρ V i) :=
  (FBetti(i)).map b.op

set_option hygiene false in
local notation "bettiMap(" a "," i ")" => componentBettiMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q ρ u smallArrow(a) i

omit hs [HasDerivedCategory.{wR} (ModuleCat.{0} R)] in
private theorem rationalCohomologyProductSquare {Z Z' : J} (a : Z ⟶ Z') (i : ℕ) :
    rationalPull(a,i) ≫ (eP(Z',i)).hom =
      (eP(Z,i)).hom ≫ bettiMap(a,i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  funext j
  exact cmHarrisTopologicalRationalCohomologyProductIso_pushforward D C preservation
    composition unitCoherence associativity comparison symmetry stability square universality
    dualityNaturality polarizationStability compatibility h htor q u ρ smallArrow(a) i x j

private theorem scalar_composite_naturality {B : Type uB} [Category.{vB} B] [Preadditive B]
    {L L' T T' Q Q' M M' : B}
    (eI : L ≅ T) (eI' : L' ≅ T') (eB : Q ≅ T) (eB' : Q' ≅ T')
    (eP : Q ≅ M) (eP' : Q' ≅ M') (k : ℕ)
    {f : L ⟶ L'} {t : T ⟶ T'} {b : Q ⟶ Q'} {g : M ⟶ M'}
    (hI : f ≫ eI'.hom = eI.hom ≫ (k • t))
    (hB : b ≫ eB'.hom = eB.hom ≫ t)
    (hP : b ≫ eP'.hom = eP.hom ≫ g) :
    f ≫ (eI' ≪≫ eB'.symm ≪≫ eP').hom =
      (eI ≪≫ eB.symm ≪≫ eP).hom ≫ (k • g) := by
  have hB' : t ≫ eB'.inv = eB.inv ≫ b := by
    apply (cancel_mono eB'.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, hB, Iso.inv_hom_id_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% hI, Preadditive.nsmul_comp,
    reassoc_of% hB', hP, Preadditive.comp_nsmul]

set_option maxHeartbeats 2500000 in
include hCompat in
/-- The two canonical coefficient comparisons and the Betti product comparison
give the scaled cohomology isomorphism as soon as the integral scalar square
is known. -/
def cmHarrisScaledIntegralToBettiIso (i : ℕ) :
    IF(i) ⋙ ExtR ≅ scaledBetti(i) := by
  let e (Z : J) : (ExtR).obj ((IF(i)).obj Z) ≅ (ExtK).obj ((FBetti(i)).obj (op level(Z))) :=
    eI(Z,i) ≪≫ (eB(Z,i)).symm ≪≫ (ExtK).mapIso (eP(Z,i))
  refine NatIso.ofComponents (F := IF(i) ⋙ ExtR) (G := scaledBetti(i)) (fun Z => e Z) ?_
  intro Z Z' a
  let k := power(Z,Z')
  have hI : (ExtR).map ((IF(i)).map a) ≫ (eI(Z',i)).hom =
      (eI(Z,i)).hom ≫ (k • completedPull(a,i)) :=
    integralCohomologyScalarSquare D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q
      p ρ u existence geometry hRigid l hunit hacyclic hCompat a i
  have hB : (ExtK).map rationalPull(a,i) ≫ (eB(Z',i)).hom =
      (eB(Z,i)).hom ≫ completedPull(a,i) :=
    cmHarrisTopologicalRationalCohomologyToCompleted_pushforward D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q u ρ p l smallArrow(a) i
  have hP : rationalPull(a,i) ≫ (eP(Z',i)).hom =
      (eP(Z,i)).hom ≫ bettiMap(a,i) :=
    rationalCohomologyProductSquare D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility
      h htor q p ρ u a i
  have hP' : (ExtK).map rationalPull(a,i) ≫ (ExtK).map (eP(Z',i)).hom =
      (ExtK).map (eP(Z,i)).hom ≫ (ExtK).map bettiMap(a,i) := by
    rw [← Functor.map_comp, hP, Functor.map_comp]
  have hs : (scaledBetti(i)).map a = k • (ExtK).map bettiMap(a,i) := by
    change (harrisCoefficientPrime p : S) ^ (Z.unop.scale - Z'.unop.scale) •
        (ExtK).map bettiMap(a,i) = _
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  change (ExtR).map ((IF(i)).map a) ≫ (e Z').hom = (e Z).hom ≫ (scaledBetti(i)).map a
  rw [hs]
  exact scalar_composite_naturality eI(Z,i) eI(Z',i) eB(Z,i) eB(Z',i)
    ((ExtK).mapIso (eP(Z,i))) ((ExtK).mapIso (eP(Z',i))) k hI hB hP'

set_option hygiene false in
local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable [hS : ∀ U : SmallCMLevel D, HasDerivedCategory.{wS}
    (EtaleDerivedSections.ModuleSheaf ((geometricSchemes).obj U) R)]

set_option maxHeartbeats 1500000 in
/-- Given the Artin unit and acyclicity and the coefficient transporter
square, the λ-adic Betti comparison is natural on the ordinary Harris tower. -/
def cmHarrisLambdaBettiComparisonIso_of_coefficientScalarTransport (i : ℕ) :
    cmHarrisLambdaLevelCohomology D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q p ρ existence geometry hRigid l i ⋙
        Action.forget (ModuleCat.{0} S) (Field.absoluteGaloisGroup F) ≅
      FBetti(i) ⋙ ExtK := by
  let adicComparison := cmHarrisScaledTopologicalLambdaCohomologyIso.{wS, wT, wR} D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q φ p ρ existence geometry hRigid hunit hacyclic l i
  let integralComparison := cmHarrisScaledIntegralCohomologyIso.{wT, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ u existence geometry hRigid hunit hacyclic i
  let bettiComparison := cmHarrisScaledIntegralToBettiIso.{wT, wR} D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q p ρ u existence geometry hRigid l
    hunit hacyclic (hCompat := hCompat) i
  exact cmHarrisLambdaBettiComparisonIsoOfScaled.{wS, wR} D ρ C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q existence geometry hRigid p l i u.index
    (adicComparison ≪≫ Functor.isoWhiskerRight integralComparison.symm ExtR ≪≫ bettiComparison)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
