import Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSectionSystem

/-! # Values of the analytic torsion sections on the Betti copies -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry Opposite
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

local instance sectionValueIndexTopology : TopologicalSpace u.index := ⊥
local instance sectionValueIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩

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
local notation "P(" O ")" => cmHarrisTopologicalCoefficientSectionProductIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "eCsys" => cmHarrisComplexEtaleCoefficientSystemAssociatedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence
  geometry hRigid
set_option hygiene false in
local notation "Eopen" => opensSheafEquiv Xcl Mod
set_option hygiene false in
local notation "valC(" i ")" => (ArtinComparison.inverseImageAssociatedIso X R ((covers).action i)
  (hcovers i)).app (M(i))
set_option hygiene false in
local notation "AS(" i ")" => (etaleAssociatedFunctor (X).left ((covers).action i)).obj (M(i))

/-- The value of the identification of analytic torsion sections with the finite
Betti sections, at a point of a Betti copy: it is the locally constant function of
the associated section obtained from the classical comparison, evaluated at the
corresponding point of the product of the complex coefficient cover with the open. -/
theorem cmHarrisTopologicalCoefficientSectionProductIso_hom_apply (O : Opens Xcl) (i : ℕᵒᵖ)
    (v : ((topSystem).obj i).obj.obj (op O)) (j : u.index)
    (x : transport(incl(i)) ⁻¹' (U(O,j) : Set Sh)) :
    (((P(O)).hom.app i v) j).val x =
      constantAssociatedSectionFunction R (Y(i)) (M(i)) W(O)
        ((valC(i)).hom.hom.app (op W(O))
          (((Eopen).unitIso.hom.app ((ArtinComparison.inverseImage X R).obj AS(i))).hom.app (op O)
            (((ArtinComparison.inverseImage X R).map ((eCsys).hom.app i)).hom.app (op O) v)))
        ((e(O,i)).symm ⟨j, x⟩) := by
  let g := (eCsys).hom.app i
  have hnat := congr_app (congrArg (fun a => a.hom)
    ((Eopen).unitIso.hom.naturality ((ArtinComparison.inverseImage X R).map g))) (op O)
  have hv := ConcreteCategory.congr_hom hnat v
  change constantAssociatedSectionFunction R (Y(i)) (M(i)) W(O)
    ((valC(i)).hom.hom.app (op W(O))
      (((Eopen).functor.map ((ArtinComparison.inverseImage X R).map g)).hom.app (op W(O))
        (((Eopen).unitIso.hom.app ((topSystem).obj i)).hom.app (op O) v)))
    ((e(O,i)).symm ⟨j, x⟩) = _
  exact (congrArg (fun z => constantAssociatedSectionFunction R (Y(i)) (M(i)) W(O)
    ((valC(i)).hom.hom.app (op W(O)) z) ((e(O,i)).symm ⟨j, x⟩)) hv).symm

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
