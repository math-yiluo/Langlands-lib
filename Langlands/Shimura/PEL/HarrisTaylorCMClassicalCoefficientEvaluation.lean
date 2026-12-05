import Langlands.Shimura.PEL.HarrisTaylorCMClassicalCoefficientCharts
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSectionLimit
import Langlands.Shimura.Coefficients.TopologicalTorsorOpenTrivialization

/-! # Evaluation of the finite and integral Betti coefficients on contractible opens -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry ContinuousMap
open Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry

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

set_option hygiene false in
local notation "geometricOver" => cmGeometricOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D) [Module.Finite ℚ A]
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
local notation "R" => HarrisCoefficientIntegers K p

open Langlands.AlgebraicGeometry.PointTopology

variable (u : CMHarrisComplexUniformization D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q)

set_option hygiene false in
local notation "complexOver" => cmHarrisComplexOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding
set_option hygiene false in
local notation "X" => (complexOver).obj U
set_option hygiene false in
local notation "m" => harrisCoefficientPrime p
set_option hygiene false in
local notation "hm" => harrisCoefficientPrime_ne_zero p
set_option hygiene false in
local notation "covers" => cmHarrisComplexCoefficientEtaleDiagram D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid
set_option hygiene false in
local notation "levels" => cmHarrisCoefficientLevels D ρ p U m hm
set_option hygiene false in
local notation "incl(" i ")" => (cmHarrisCoefficientLevelProjection D ρ p U m hm).app i
set_option hygiene false in
local notation "topCover(" i ")" => (ArtinComparison.classicalSiteMap X).obj ((covers).obj.obj i)
set_option hygiene false in
local notation "coverIso(" i ")" => cmHarrisComplexCoefficientCoverLevelIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p
  existence geometry hRigid i
set_option hygiene false in
local notation "baseHomeo(" V ")" => CMHarrisComplexUniformization.baseChangedHomeomorph D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q u V
set_option hygiene false in
local notation "transport(" f ")" => (C.tower.map ((cmHarrisInverseOppositeLevel D).map f))

open Langlands.Topology Langlands.Shimura.Coefficients
open TopCat.LocalHomeomorphOver

local instance coefficientEvaluationIndexTopology : TopologicalSpace u.index := ⊥
local instance coefficientEvaluationIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩

set_option hygiene false in
local notation "Sh" => cmHarrisComplexPoints D C U
set_option hygiene false in
local notation "Xcl" => ArtinComparison.complexPoints X
set_option hygiene false in
local notation "G(" i ")" => (cmHarrisCoefficientGroups D ρ p U m hm).obj i
set_option hygiene false in
local notation "Csys" => cmHarrisCoefficientDiagram D ρ p U m hm
set_option hygiene false in
local notation "Y(" i ")" => ((ArtinComparison.classicalSiteMap X).mapAction (G(i))).obj ((covers).action i)
set_option hygiene false in
local notation "M(" i ")" => (Csys).action i
set_option hygiene false in
local notation "S" => topology Xcl
set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "E(" i ")" => cmHarrisComplexCoefficientCoverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i
set_option hygiene false in
local notation "W(" O ")" => (opensInclusion Xcl).obj O
set_option hygiene false in
local notation "deck(" O "," i "," a ")" => cmHarrisBettiCoefficientDeck D C ρ p U m hm O (i).unop a
set_option hygiene false in
local notation "Sec(" O "," i ")" => cmHarrisBettiCoefficientSections D C ρ p U m hm O (i).unop

private instance : HasSheafify S Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology Xcl) S (opensInclusion Xcl)

set_option hygiene false in
local notation "U(" O "," j ")" => cmHarrisCoefficientComponentOpen D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j
set_option hygiene false in
local notation "e(" O "," i ")" => cmHarrisCoefficientOpenProductHomeomorph D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i
set_option hygiene false in
local notation "L(" O "," i ")" => cmHarrisClassicalAssociatedSectionsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i
set_option hygiene false in
local notation "hcovers" => cmHarrisComplexCoefficientEtaleDiagram_isFiniteGeometricTorsor D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid
set_option hygiene false in
local notation "classicalAssoc" => cmHarrisComplexClassicalAssociatedCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid
set_option hygiene false in
local notation "topSystem" => cmHarrisComplexTopologicalCoefficientSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid
set_option hygiene false in
local notation "Q(" O "," j "," i ")" => cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,j)) (i).unop
set_option hygiene false in
local notation "SS(" O "," j ")" => cmHarrisBettiCoefficientSectionSystem D C ρ p U m hm (U(O,j))

set_option hygiene false in
local notation "Up(" O "," j ")" => cmHarrisComplexProjection D C U ⁻¹' (U(O,j) : Set Sh)
set_option hygiene false in
local notation "hT(" i ")" => ArtinComparison.classicalAction_fibresSimplyTransitive X
  ((covers).action i) (hcovers i)
set_option hygiene false in
local notation "hS(" i ")" => ArtinComparison.classicalAction_surjective X ((covers).action i) (hcovers i)
set_option hygiene false in
local notation "η" => cmHarrisComplexTopologicalCoefficientSystemAssociatedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid

set_option hygiene false in
local notation "s" => cmHarrisCoefficientOpenSection D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x
set_option hygiene false in
local notation "lift" => cmHarrisCoefficientOpenBasedLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

private theorem cmHarrisCoefficientOpenSection_snd (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    (prod.snd : (Y(i)).V ⨯ W(O) ⟶ W(O)).left ∘ s i = _root_.id := by
  funext y
  exact cmHarrisCoefficientOpenSection_proj D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x i y

set_option hygiene false in
local notation "hs" => cmHarrisCoefficientOpenSection_snd D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

/-- On a contractible open, each of the actual analytic coefficient sheaves is constant. -/
def cmHarrisTopologicalCoefficientOnOpenConstantIso (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    (O.isOpenEmbedding.sheafPullback Mod).obj ((topSystem).obj i) ≅
      (constantSheaf (Opens.grothendieckTopology (TopCat.of O)) Mod).obj (M(i)).V :=
  (O.isOpenEmbedding.sheafPullback Mod).mapIso ((η).app i) ≪≫
    topologicalAssociatedRestrictionConstantIso (Y(i)) O R (M(i)) (hT(i)) (hS(i)) (s i) (hs i)

include existence geometry hRigid in
/-- Evaluation at the fine image of the specified lift is bijective on the finite Betti
coefficient module. The analytic associated sheaf admits the same evaluation map. -/
theorem cmHarrisBettiCoefficientEvaluation_bijective (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    Function.Bijective (fun t : Sec(U(O,j),i) => t.val (Q(O,j,i) x)) := by
  classical
  let E := topologicalAssociatedSectionsEvaluationIso (Y(i)) O R (M(i))
    (hT(i)) (hS(i)) (s i) (hs i) (lift i)
  let e := (L(O,i)).toLinearEquiv
  have he (t : ((constantAssociatedFunctor S (Y(i))).obj (M(i))).obj.obj (op W(O))) :
      E.hom t = ((L(O,i)).hom t j).val (Q(O,j,i) x) := by
    rw [cmHarrisClassicalAssociatedSectionsIso_hom_apply]
    exact topologicalAssociatedSectionsEvaluationIso_hom_apply (Y(i)) O R (M(i))
      (hT(i)) (hS(i)) (s i) (hs i) t (lift i)
  constructor
  · intro t t' ht
    have heq : E.toLinearEquiv (e.symm (Pi.single j t)) =
        E.toLinearEquiv (e.symm (Pi.single j t')) := by
      change E.hom ((L(O,i)).inv (Pi.single j t)) = E.hom ((L(O,i)).inv (Pi.single j t'))
      rw [he, he]
      change (e (e.symm (Pi.single j t)) j).val (Q(O,j,i) x) =
        (e (e.symm (Pi.single j t')) j).val (Q(O,j,i) x)
      rw [e.apply_symm_apply, e.apply_symm_apply, Pi.single_eq_same, Pi.single_eq_same]
      exact ht
    have hh := e.symm.injective (E.toLinearEquiv.injective heq)
    simpa using congrFun hh j
  · intro v
    obtain ⟨t, ht⟩ := E.toLinearEquiv.surjective v
    exact ⟨(L(O,i)).hom t j, (he t).symm.trans ht⟩

variable [LocallyConnectedSpace C.Domain]

include existence geometry hRigid in
/-- Evaluation identifies integral sections on the corresponding Betti open with its
transported lattice, using the finite comparison at every stage. -/
theorem cmHarrisIntegralBettiEvaluation_bijective (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) :
    Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U (U(O,j)) x) :=
  cmHarrisIntegralBettiEvaluation_bijective_of_finite D C ρ p U (U(O,j)) x
    (cmHarrisBettiCoefficientEvaluation_bijective D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
