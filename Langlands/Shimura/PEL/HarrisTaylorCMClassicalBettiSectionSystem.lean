import Langlands.Shimura.PEL.HarrisTaylorCMClassicalAssociatedSystem
import Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSections

/-! # The finite Betti section diagram of the Harris coefficients -/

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

local instance sectionSystemIndexTopology : TopologicalSpace u.index := ⊥
local instance sectionSystemIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩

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

/-- The diagram of finite Betti sections on each induced open, with the original
reduction and descent maps. -/
def cmHarrisBettiSectionProductSystem (O : Opens Xcl) : ℕᵒᵖ ⥤ Mod where
  obj i := ModuleCat.of R (∀ j : u.index, (SS(O,j)).obj i)
  map f := ModuleCat.ofHom (LinearMap.pi fun j =>
    ((SS(O,j)).map f).hom.comp (LinearMap.proj j))
  map_id i := by ext x j; exact ConcreteCategory.congr_hom ((SS(O,j)).map_id i) (x j)
  map_comp f g := by ext x j; exact ConcreteCategory.congr_hom ((SS(O,j)).map_comp f g) (x j)

/-- On an open of the complex level the classical associated section isomorphisms
commute with all torsion reductions. -/
def cmHarrisClassicalAssociatedSectionProductIso (O : Opens Xcl) :
    classicalAssoc ⋙ sheafToPresheaf S Mod ⋙ (evaluation _ _).obj (op W(O)) ≅
      cmHarrisBettiSectionProductSystem D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U ρ p u O := by
  refine NatIso.ofComponents (L(O,·)) ?_
  intro i j f
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  funext a
  apply Subtype.ext
  funext y
  obtain ⟨x, rfl⟩ :=
    (isQuotientMap_cmHarrisBettiCoefficientProjection D C ρ p U m hm (U(O,a)) j.unop).surjective y
  change ((L(O,j)).hom (((classicalAssoc).map f).hom.app (op W(O)) t) a).val (Q(O,a,j) x) =
    (cmHarrisBettiCoefficientReduce D C ρ p U m hm (U(O,a)) f ((L(O,i)).hom t a)).val (Q(O,a,j) x)
  rw [cmHarrisBettiCoefficientReduce_apply, cmHarrisClassicalAssociatedSectionsIso_hom_apply,
    cmHarrisClassicalAssociatedSectionsIso_hom_apply]
  let y := (e(O,i)).symm ⟨a, Q(O,a,i) x⟩
  let φ := ((cmHarrisCoefficientGroups D ρ p U m hm).map f).hom
  let b := ((ArtinComparison.classicalSiteMap X).mapAction (G(i))).map ((covers).transition f)
  let r := (Csys).transition f
  let w := ((classicalAssoc).map f).hom.app (op W(O)) t
  have hmap := ArtinComparison.classicalAssociatedSystem_map_comparison X R covers hcovers Csys f
  have he := congrArg (fun g => g.hom.app (op W(O)) t) hmap
  change (constantCrossCoverMap S φ b (𝟙 ((Action.res Mod φ).obj (M(j))))).hom.app (op W(O)) w =
    ((constantAssociatedFunctor S (Y(i))).map r).hom.app (op W(O)) t at he
  have hsec := congrArg (fun v => constantAssociatedSectionFunction R (Y(i))
    ((Action.res Mod φ).obj (M(j))) W(O) v y) he
  rw [constantAssociatedSectionFunction_crossCover, constantAssociatedSectionFunction_map] at hsec
  change constantAssociatedSectionFunction R (Y(j)) (M(j)) W(O) w
    ((prod.map b.hom (𝟙 W(O))).left y) = (Csys).obj.map f
      (constantAssociatedSectionFunction R (Y(i)) (M(i)) W(O) t y) at hsec
  rw [show b.hom = (ArtinComparison.classicalSiteMap X).map ((covers).obj.map f) by rfl] at hsec
  rw [← cmHarrisCoefficientOpenProductHomeomorph_map D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O f a x]
  exact hsec

/-- Evaluation of the original analytic torsion sheaves is the product of the
finite Betti section diagrams over the corresponding component opens. -/
def cmHarrisTopologicalCoefficientSectionProductIso (O : Opens Xcl) :
    topSystem ⋙ sheafToPresheaf (Opens.grothendieckTopology Xcl) Mod ⋙ (evaluation _ _).obj (op O) ≅
      cmHarrisBettiSectionProductSystem D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q U ρ p u O :=
  Functor.isoWhiskerRight
    (cmHarrisComplexTopologicalCoefficientSystemAssociatedIso D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid)
    (sheafToPresheaf (Opens.grothendieckTopology Xcl) Mod ⋙ (evaluation _ _).obj (op O)) ≪≫
  cmHarrisClassicalAssociatedSectionProductIso D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O

set_option hygiene false in
local notation "P(" O ")" => cmHarrisTopologicalCoefficientSectionProductIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "η" => cmHarrisComplexTopologicalCoefficientSystemAssociatedIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q u.embedding U ρ p existence geometry hRigid

/-- The identification of analytic torsion sections intertwines every restriction of opens. -/
theorem cmHarrisTopologicalCoefficientSectionProductIso_restrict {O O' : Opens Xcl}
    (hO : O' ≤ O) (i : ℕᵒᵖ) (j : u.index) (s : ((topSystem).obj i).obj.obj (op O)) :
    ((P(O')).hom.app i (((topSystem).obj i).obj.map (homOfLE hO).op s) j) =
      cmHarrisBettiCoefficientSectionsRestrict D C ρ p U m hm
        (cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u hO j) i.unop
        ((P(O)).hom.app i s j) := by
  apply Subtype.ext
  funext x
  let t := ((η).hom.app i).hom.app (op O) s
  have hr := NatTrans.naturality_apply ((η).hom.app i).hom (homOfLE hO).op s
  change ((L(O',i)).hom (((η).hom.app i).hom.app (op O')
    (((topSystem).obj i).obj.map (homOfLE hO).op s)) j).val x =
      ((L(O,i)).hom t j).val (Set.inclusion (Set.preimage_mono
        (cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u hO j)) x)
  rw [hr]
  exact cmHarrisClassicalAssociatedSectionsIso_hom_restrict D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u hO i t j x

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
