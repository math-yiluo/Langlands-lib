import Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSectionSystem
import Langlands.Shimura.Coefficients.TopologicalTorsorOpenSections
import Langlands.Topology.CompatibleCoveringSections

/-! # Compatible frames of the finite Harris coefficient covers on contractible opens -/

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

local instance coefficientChartsIndexTopology : TopologicalSpace u.index := ⊥
local instance coefficientChartsIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩
private local instance (V : SmallCMLevel D) : TopologicalSpace (RingPoint ℂ ((complexOver).obj V) ℂ) :=
  schemePointTopology ℂ ((complexOver).obj V) ℂ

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

/-- The diagram of actual topological coefficient covers restricted to one open. -/
def cmHarrisCoefficientOpenCoverDiagram (O : Opens Xcl) : ℕᵒᵖ ⥤ TopCat.{0} :=
  ((covers).obj ⋙ ArtinComparison.classicalSiteMap X) ⋙ openProductDomain O

set_option hygiene false in
local notation "T(" O ")" => cmHarrisCoefficientOpenCoverDiagram D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O

/-- The restricted covers are a diagram over the same base open. -/
def cmHarrisCoefficientOpenCoverProjection (O : Opens Xcl) :
    T(O) ⟶ (Functor.const ℕᵒᵖ).obj (TopCat.of O) :=
  Functor.whiskerLeft ((covers).obj ⋙ ArtinComparison.classicalSiteMap X)
    (openProductDomainProjection O)

set_option hygiene false in
local notation "π(" O ")" => cmHarrisCoefficientOpenCoverProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "Up(" O "," j ")" => cmHarrisComplexProjection D C U ⁻¹' (U(O,j) : Set Sh)

/-- A point of the open represented by one lift in the adelic domain on the specified copy. -/
def cmHarrisCoefficientOpenBasePoint (O : Opens Xcl) (j : u.index) (x : Up(O,j)) : O :=
  ⟨(baseHomeo(U)).symm (j, cmHarrisComplexProjection D C U x.val), x.property⟩

set_option hygiene false in
local notation "basePt" => cmHarrisCoefficientOpenBasePoint D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U u O j x

/-- The same adelic representative determines a point of every coefficient cover. -/
def cmHarrisCoefficientOpenBasedLift (O : Opens Xcl) (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    (T(O)).obj i :=
  (e(O,i)).symm ⟨j, Q(O,j,i) x⟩

set_option hygiene false in
local notation "lift" => cmHarrisCoefficientOpenBasedLift D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

@[simp] theorem cmHarrisCoefficientOpenBasedLift_proj (O : Opens Xcl) (j : u.index) (x : Up(O,j))
    (i : ℕᵒᵖ) : (π(O)).app i (lift i) = basePt := by
  let p₁ : (Y(i)).V ⨯ W(O) ⟶ (Y(i)).V := prod.fst
  let p₂ : (Y(i)).V ⨯ W(O) ⟶ W(O) := prod.snd
  have he : E(i) (p₁.left (lift i)) = (j, (Q(O,j,i) x).val) := by
    have hl := cmHarrisCoefficientOpenProductHomeomorph_fst D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i (lift i)
    exact hl.symm.trans (congrArg (fun z => (z.1, z.2.val)) ((e(O,i)).apply_symm_apply _))
  have hp := productOpenProjection_eq (Y(i)) O (lift i)
  change (Y(i)).V.hom (p₁.left (lift i)) = (W(O)).hom (p₂.left (lift i)) at hp
  change id (α := O) (p₂.left (lift i)) = basePt
  apply Subtype.ext
  change (W(O)).hom (p₂.left (lift i)) = ((baseHomeo(U)).symm (j, cmHarrisComplexProjection D C U x.val))
  rw [← hp]
  apply (baseHomeo(U)).injective
  rw [Homeomorph.apply_symm_apply]
  refine (cmHarrisComplexCoefficientCoverHomeomorph_projection D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u i
    (p₁.left (lift i))).trans ?_
  rw [he]
  change (j, (cmHarrisComplexPointTower D C).map (incl(i))
    (cmHarrisComplexProjection D C ((levels).obj i) x.val)) = _
  rw [show incl(i) = smallCMInclusion D (cmHarrisCoefficientLevel_le D ρ p U m hm i.unop) by rfl,
    cmHarrisComplexPointTower_inclusion_projection]
  rfl

@[simp] theorem cmHarrisCoefficientOpenBasedLift_map (O : Opens Xcl) (j : u.index) (x : Up(O,j))
    {i i' : ℕᵒᵖ} (f : i ⟶ i') : (T(O)).map f (lift i) = lift i' :=
  cmHarrisCoefficientOpenProductHomeomorph_map D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O f j x

set_option hygiene false in
local notation "hT(" i ")" => ArtinComparison.classicalAction_fibresSimplyTransitive X
  ((covers).action i) (hcovers i)
set_option hygiene false in
local notation "hS(" i ")" => ArtinComparison.classicalAction_surjective X ((covers).action i) (hcovers i)

private theorem cmHarrisCoefficientOpenCover_isCoveringMap (O : Opens Xcl) (i : ℕᵒᵖ) :
    IsCoveringMap ((π(O)).app i) :=
  productOpenProjection_isCoveringMap (Y(i)) O (hT(i)) (hS(i))

private theorem cmHarrisCoefficientOpenSection_exists (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    ∃ s : C(O, (T(O)).obj i), (π(O)).app i ∘ s = _root_.id ∧ s basePt = lift i := by
  let : MulAction (G(i)) ((T(O)).obj i) := productDeckAction (Y(i)) O
  let : ContinuousConstSMul (G(i)) ((T(O)).obj i) := productDeckActionContinuous (Y(i)) O
  exact exists_basedCoveringSection basePt
    (cmHarrisCoefficientOpenCover_isCoveringMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O i)
    (productOpenProjection_surjective (Y(i)) O (hS(i))) (productDeckAction_snd (Y(i)) O)
    (fun z z' e => (productOpenProjection_fibresSimplyTransitive (Y(i)) O (hT(i)) z z' e).exists)
    (lift i) (cmHarrisCoefficientOpenBasedLift_proj D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x i)

set_option hygiene false in
local notation "hexists" => cmHarrisCoefficientOpenSection_exists D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

/-- The compatible covering sections based at the fixed adelic lift. -/
def cmHarrisCoefficientOpenSection (O : Opens Xcl) [ContractibleSpace O] (j : u.index)
    (x : Up(O,j)) (i : ℕᵒᵖ) : C(O, (T(O)).obj i) :=
  coveringSections basePt (T(O)) (π(O)) lift hexists i

set_option hygiene false in
local notation "secs" => cmHarrisCoefficientOpenSection D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x

@[simp] theorem cmHarrisCoefficientOpenSection_proj (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) (y : O) :
    (π(O)).app i (secs i y) = y := coveringSections_proj basePt (T(O)) (π(O)) lift hexists i y

@[simp] theorem cmHarrisCoefficientOpenSection_base (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) (i : ℕᵒᵖ) :
    secs i basePt = lift i := coveringSections_base basePt (T(O)) (π(O)) lift hexists i

/-- The based sections are compatible with all the maps in the coefficient cover diagram. -/
theorem cmHarrisCoefficientOpenSection_map (O : Opens Xcl) [ContractibleSpace O]
    (j : u.index) (x : Up(O,j)) {i i' : ℕᵒᵖ} (f : i ⟶ i') (y : O) :
    (T(O)).map f (secs i y) = secs i' y :=
  coveringSections_naturality basePt (T(O)) (π(O))
    (cmHarrisCoefficientOpenCover_isCoveringMap D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O)
    lift (fun f' => cmHarrisCoefficientOpenBasedLift_map D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O j x f')
    hexists f y

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
