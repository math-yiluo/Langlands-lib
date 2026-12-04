import Langlands.Shimura.PEL.HarrisTaylorCMClassicalBettiSectionSystem
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSectionLimit

/-! # Sections of the inverse limit of the analytic Harris torsion sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite AlgebraicGeometry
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

local instance integralSectionsIndexTopology : TopologicalSpace u.index := ⊥
local instance integralSectionsIndexDiscrete : DiscreteTopology u.index := ⟨rfl⟩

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

variable [LocallyConnectedSpace C.Domain]

set_option hygiene false in
local notation "IL(" O "," j ")" => cmHarrisIntegralBettiLocalSections D C ρ p U (U(O,j) : Set Sh)
set_option hygiene false in
local notation "P(" O ")" => cmHarrisBettiSectionProductSystem D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p u O
set_option hygiene false in
local notation "β(" O ")" => cmHarrisTopologicalCoefficientSectionProductIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O
set_option hygiene false in
local notation "ev(" O ")" => sheafToPresheaf (Opens.grothendieckTopology Xcl) Mod ⋙
  (evaluation _ _).obj (op O)
set_option hygiene false in
local notation "eLim(" O "," j ")" => cmHarrisBettiSectionLimitEquiv D C ρ p U (U(O,j))
set_option hygiene false in
local notation "red(" O "," j ")" => cmHarrisBettiLatticeReduceDiagram D C ρ p U m hm (U(O,j))

/-- The actual integral analytic coefficient sheaf is the limit of the original torsion
diagram, with its original reduction morphisms. -/
def cmHarrisTopologicalIntegralCoefficientSheaf : TopCat.Sheaf Mod Xcl := limit topSystem

set_option hygiene false in
local notation "Aint" => cmHarrisTopologicalIntegralCoefficientSheaf D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u

/-- The compatible reductions on the transported integral lattice give a cone on the
finite Betti section diagram. -/
def cmHarrisIntegralBettiSectionProductCone (O : Opens Xcl) : Cone (P(O)) where
  pt := ModuleCat.of R (∀ j : u.index, IL(O,j))
  π :=
    { app i := ModuleCat.ofHom (LinearMap.pi fun j => ((red(O,j)).app i).hom.comp (LinearMap.proj j))
      naturality {i i'} f := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        funext j
        exact ConcreteCategory.congr_hom ((red(O,j)).naturality f) (s j) }

set_option hygiene false in
local notation "cone(" O ")" => cmHarrisIntegralBettiSectionProductCone D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p u O

private def compatibleSectionFamily (O : Opens Xcl) (c : Cone (P(O))) (j : u.index) :
    c.pt →ₗ[R] ModuleCat.sectionsSubmodule (SS(O,j)) where
  toFun z := ⟨fun i => (c.π.app i z) j, fun f =>
    congrArg (fun g => g z j) (c.w f)⟩
  map_add' z z' := by
    apply Subtype.ext
    funext i
    exact congrFun ((c.π.app i).hom.map_add z z') j
  map_smul' r z := by
    apply Subtype.ext
    funext i
    exact congrFun ((c.π.app i).hom.map_smul r z) j

/-- The fixed-lattice section completion result, applied on every uniformization copy,
makes the integral section cone a limit cone. -/
def cmHarrisIntegralBettiSectionProductConeIsLimit (O : Opens Xcl) : IsLimit (cone(O)) where
  lift c := ModuleCat.ofHom (LinearMap.pi fun j => (eLim(O,j)).symm.toLinearMap.comp
    (compatibleSectionFamily D C preservation composition unitCoherence associativity comparison
      symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
      q U ρ p u O c j))
  fac c i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext j
    exact congrArg (fun t : ModuleCat.sectionsSubmodule (SS(O,j)) => t.val i)
      ((eLim(O,j)).apply_symm_apply
        (compatibleSectionFamily D C preservation composition unitCoherence associativity comparison
          symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
          q U ρ p u O c j z))
  uniq c f hf := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    funext j
    apply (eLim(O,j)).injective
    change eLim(O,j) (f z j) = eLim(O,j) ((eLim(O,j)).symm
      (compatibleSectionFamily D C preservation composition unitCoherence associativity comparison
        symmetry stability square universality dualityNaturality polarizationStability compatibility h htor
        q U ρ p u O c j z))
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    funext i
    exact congrArg (fun g => g z j) (hf i)

/-- Sections of the limit of the analytic coefficient sheaves are the product of the
transported integral Betti section modules. -/
def cmHarrisTopologicalIntegralSectionsIso (O : Opens Xcl) :
    (ev(O)).obj Aint ≅ (cone(O)).pt :=
  preservesLimitIso (ev(O)) topSystem ≪≫ HasLimit.isoOfNatIso (β(O)) ≪≫
    (limit.isLimit (P(O))).conePointUniqueUpToIso
      (cmHarrisIntegralBettiSectionProductConeIsLimit D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U ρ p u O)

set_option hygiene false in
local notation "γ(" O ")" => cmHarrisTopologicalIntegralSectionsIso D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q U ρ p existence geometry hRigid u O

/-- The section isomorphism sends the actual maps of the limit cone to lattice reduction. -/
@[reassoc] theorem cmHarrisTopologicalIntegralSectionsIso_proj (O : Opens Xcl) (i : ℕᵒᵖ) :
    (γ(O)).hom ≫ (cone(O)).π.app i = (ev(O)).map (limit.π topSystem i) ≫ (β(O)).hom.app i := by
  simp only [cmHarrisTopologicalIntegralSectionsIso, Iso.trans_hom, Category.assoc,
    IsLimit.conePointUniqueUpToIso_hom_comp, limit.cone_π, HasLimit.isoOfNatIso_hom_π,
    preservesLimitIso_hom_π_assoc]

/-- Sections of the limit sheaf restrict as the original integral equivariant functions. -/
theorem cmHarrisTopologicalIntegralSectionsIso_restrict {O O' : Opens Xcl} (hO : O' ≤ O)
    (s : (Aint).obj.obj (op O)) (j : u.index) :
    (γ(O')).hom ((Aint).obj.map (homOfLE hO).op s) j =
      cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U (U(O,j) : Set Sh)
        (cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
          associativity comparison symmetry stability square universality dualityNaturality
          polarizationStability compatibility h htor q U u hO j) ((γ(O)).hom s j) := by
  let hJ := cmHarrisCoefficientComponentOpen_mono D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U u hO j
  apply (eLim(O',j)).injective
  apply Subtype.ext
  funext i
  change (cmHarrisBettiLatticeReduce D C ρ p U m hm (U(O',j)) i.unop
    ((γ(O')).hom ((Aint).obj.map (homOfLE hO).op s) j)) =
      cmHarrisBettiLatticeReduce D C ρ p U m hm (U(O',j)) i.unop
        (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U (U(O,j) : Set Sh) hJ ((γ(O)).hom s j))
  rw [cmHarrisBettiLatticeReduce_restrict]
  have he (V : Opens Xcl) (t : (Aint).obj.obj (op V)) :
      cmHarrisBettiLatticeReduce D C ρ p U m hm (U(V,j)) i.unop ((γ(V)).hom t j) =
        (β(V)).hom.app i ((limit.π topSystem i).hom.app (op V) t) j :=
    congrArg (fun g => g t j) (cmHarrisTopologicalIntegralSectionsIso_proj D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p existence geometry hRigid u V i)
  rw [he, he]
  have hn := NatTrans.naturality_apply (limit.π topSystem i).hom (homOfLE hO).op s
  refine (congrArg (fun t => (β(O')).hom.app i t j) hn).trans ?_
  exact cmHarrisTopologicalCoefficientSectionProductIso_restrict D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q U ρ p existence geometry hRigid u hO i j
    ((limit.π topSystem i).hom.app (op O) s)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
