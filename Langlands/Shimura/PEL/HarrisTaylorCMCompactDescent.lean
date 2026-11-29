import Langlands.Shimura.PEL.HarrisTaylorCMCompactPolarization
import Langlands.Shimura.PEL.HarrisTaylorCMConnectedEtaleSheafStatement

/-! # Compact Tate-normalized representatives of a matching Harris CM family -/

noncomputable section

open CategoryTheory AlgebraicGeometry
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
local notation "Rep" => CompactTateCMRepresentative D C P compatibility h htor
local notation "Witness" => CompactTateCMWitness D C P compatibility h htor
local notation "pointedClass" => CompactTateCMRepresentative.pointedClass D C P compatibility h htor
local notation "ab" x:max => letI := auxiliaryStarRing D C; (x).data.1.actionObj.abelianScheme
local notation "identityComp" a:max =>
  (HarrisGeometricPoint.mk (HarrisGeometricPoint.Ω a) (𝟙 _)).comp (HarrisGeometricPoint.hom a)

/-- A compact Tate-normalized pointed representative for each unpointed local class. -/
structure CompactTateCMDescentFamily {K : Type} (W : K → Bases) (U : HarrisLevel D)
    (v : ∀ i, (tower (W i)).obj U) where
  point (i : K) : HarrisGeometricPoint (W i).obj.left
  representative (i : K) : Rep (W i) (point i) U
  represents (i : K) : pointedClass (representative i) = (v i).val (point i)

local notation "DescentFamily" => CompactTateCMDescentFamily D C P compatibility h htor

/-- Choose compact Tate-normalized representatives at geometric points of the connected tests. -/
def CompactTateCMDescentFamily.ofClasses {K : Type} {W : K → Bases} {U : HarrisLevel D}
    (v : ∀ i, (tower (W i)).obj U) : DescentFamily W U v := by
  let points (i : K) := Classical.arbitrary (HarrisGeometricPoint (W i).obj.left)
  let ex (i : K) := exists_compactTateCMRepresentative D C P compatibility h htor
    (W i) (points i) ((v i).val (points i))
  exact ⟨points, fun i => (ex i).choose, fun i => (ex i).choose_spec⟩

variable (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})

local notation "connectedClasses" => unpointedClassTowerPresheaf D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pull" => unpointedClassTowerPullback D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  dualityNaturality polarizationStability compatibility h htor
local notation "pullAt" => CompactTateCMRepresentative.pullbackAt D C P compatibility h htor
  dualityNaturality polarizationStability
local notation "rigidity" U:max => CMGeometricCoarseRigidity D C P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability P.square P.universality
  compatibility h htor U

set_option maxHeartbeats 3200000 in
/-- On each common connected test, a matching family gives an integral witness
between the pulled-back representatives. -/
def CompactTateCMDescentFamily.overlap {S R : Bases} {K : Type} {W : K → Bases}
    {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    {i j : K} (f : R ⟶ W i) (k : R ⟶ W j) (he : f ≫ g i = k ≫ g j)
    (z : HarrisGeometricPoint R.obj.left) :
    Witness z (pullAt f z (M.representative i)) (pullAt k z (M.representative j)) := by
  have hEq : (pull f).app U (v i) = (pull k).app U (v j) := hv i j R f k he
  exact Classical.choice (nonempty_compactTateCMWitness_overlap D C P compatibility h htor
    dualityNaturality polarizationStability f z k (M.point j)
    (M.representative i) (M.representative j) (v i) (v j)
    (M.represents i) (M.represents j) hEq)

local notation "overlap" => CompactTateCMDescentFamily.overlap D C P compatibility h htor
  dualityNaturality polarizationStability

set_option maxHeartbeats 4800000 in
/-- The integral overlap comparisons satisfy the cocycle condition on every
common connected test of three members of the family. -/
theorem CompactTateCMDescentFamily.overlap_trans {S R : Bases} {K : Type} {W : K → Bases}
    {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    {i j k : K} (a : R ⟶ W i) (b : R ⟶ W j) (c : R ⟶ W k)
    (hab : a ≫ g i = b ≫ g j) (hbc : b ≫ g j = c ≫ g k)
    (z : HarrisGeometricPoint R.obj.left) :
    (overlap M g hv a b hab (identityComp z)).integralIso ≪≫
      (overlap M g hv b c hbc (identityComp z)).integralIso =
        (overlap M g hv a c (hab.trans hbc) (identityComp z)).integralIso := by
  let u := identityComp z
  let x := pullAt a u (M.representative i)
  let y := pullAt b u (M.representative j)
  let w := pullAt c u (M.representative k)
  let e := overlap M g hv a b hab u
  let f := overlap M g hv b c hbc u
  let ef := CompactTateCMWitness.trans D C P compatibility h htor u x y w e f
  exact CompactTateCMWitness.integralIso_eq D C P compatibility h htor dualityNaturality
    polarizationStability G0 hRigid z x w ef (overlap M g hv a c (hab.trans hbc) u)

set_option maxHeartbeats 4800000 in
/-- The overlap comparison restricts to every further connected test under
the canonical isomorphisms for successive base change. -/
theorem CompactTateCMDescentFamily.overlap_pullback {S R Z : Bases} {K : Type} {W : K → Bases}
    {U : HarrisLevel D} {v : ∀ i, (tower (W i)).obj U}
    (M : DescentFamily W U v) (g : ∀ i, W i ⟶ S)
    (hv : Presieve.Arrows.Compatible ((connectedClasses).flip.obj U) g v)
    (G0 : ConnectedGeometricPointHomFaithfulnessStatement.{0}) (hRigid : rigidity U)
    {i j : K} (a : R ⟶ W i) (b : R ⟶ W j) (hab : a ≫ g i = b ≫ g j)
    (k : Z ⟶ R) (z : HarrisGeometricPoint R.obj.left) (w : HarrisGeometricPoint Z.obj.left)
    (hk : (k ≫ a) ≫ g i = (k ≫ b) ≫ g j) :
    AbelianScheme.baseChangeCompIso a.hom.left k.hom.left (ab (M.representative i)) ≪≫
      ((AbelianScheme.baseChange k.hom.left).mapIso (overlap M g hv a b hab z).integralIso ≪≫
        (AbelianScheme.baseChangeCompIso b.hom.left k.hom.left (ab (M.representative j))).symm) =
      (overlap M g hv (k ≫ a) (k ≫ b) hk (identityComp w)).integralIso :=
  CompactTateCMWitness.integralIso_pullbackAt D C P compatibility h htor dualityNaturality
    polarizationStability G0 hRigid k a b z w (M.representative i) (M.representative j)
    (overlap M g hv a b hab z) (overlap M g hv (k ≫ a) (k ≫ b) hk (identityComp w))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
