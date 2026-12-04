import Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMGeometricCohomology
import Mathlib.CategoryTheory.Action.Limits
import Langlands.Geometry.EtaleGeometricCoefficientReindex

/-! # Normalized shifts of the derived Galois action -/

noncomputable section

universe wS wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.Shimura.Coefficients Langlands.Cohomology Langlands.Geometry
open EtaleInverseImage EtaleGeometricDiagram
open scoped CategoryTheory.Prod

/-- The opposite of addition by a fixed natural number. -/
def cmGeometricExponentShift (k : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ :=
  (show Monotone (fun r : ℕ => r + k) from
    fun _ _ hrs => Nat.add_le_add_right hrs k).functor.op

/-- The transition from exponent `r+k` to `r` is natural in the exponent. -/
def cmGeometricExponentReduction {B : Type*} [Category B]
    (P : ℕᵒᵖ ⥤ B) (k : ℕ) : cmGeometricExponentShift k ⋙ P ⟶ P where
  app r := P.map (homOfLE (Nat.le_add_right r.unop k)).op
  naturality r s f := by
    change P.map _ ≫ P.map _ = P.map _ ≫ P.map _
    rw [← P.map_comp, ← P.map_comp]
    congr 1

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

local notation "geometricSchemes" => cmGeometricSchemeTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
local notation "galoisMap" => cmGeometricGaloisMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

variable (U : SmallCMLevel D)

local notation "Galois" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "g" σ:max => (galoisMap σ).app U

variable [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Global.FinitePlace ℚ) (m : ℕ) (hm : m ≠ 0)
  (existence : RelativeDualSchemeExistenceStatement.{0})
  (geometry : RelativeDualSchemeGeometryStatement.{0})
  (hRigid : CMGeometricCoarseRigidity D C preservation composition
    unitCoherence associativity comparison symmetry stability square universality
    compatibility h htor U.obj)

local notation "Rcoeff" => HarrisCoefficientIntegers K p
local notation "geometricSystem" => cmHarrisGeometricCoefficientSystem D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid
local notation "coefficientIso" => cmHarrisGeometricCoefficientGaloisIso D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q U ρ p m hm
  existence geometry hRigid

local notation "shiftInclusion" => cmHarrisGeometricCoefficientShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "shiftReduction" => cmHarrisGeometricCoefficientShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "originalInclusion" => cmHarrisCoefficientShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- The original normalized shift inclusions commute with the canonical
Galois coefficient comparison, including shift zero. -/
theorem cmHarrisGeometricCoefficientGaloisIso_shiftInclusion
    (k : ℕ) (r : ℕᵒᵖ) (σ : Galois) :
    (inverseImage (g σ) Rcoeff).map ((shiftInclusion k).app r) ≫
        ((coefficientIso) σ).hom.app (op (r.unop + k)) =
      ((coefficientIso) σ).hom.app r ≫ (shiftInclusion k).app r := by
  simpa only [cmHarrisGeometricCoefficientGaloisIso_hom_app,
    cmHarrisGeometricCoefficientShiftInclusion_app, cmHarrisCoefficientShiftedSystem,
    Functor.comp_obj, Functor.op_obj, Monotone.functor_obj, Functor.comp_map] using
      (cmGeometricGaloisInverseImageIso D C preservation composition unitCoherence
        associativity comparison symmetry stability square universality dualityNaturality
        polarizationStability compatibility h htor q U Rcoeff σ).hom.naturality
          ((originalInclusion k).app r)

local notation "coefficientSchemes" => cmGeometricGaloisCoefficientSchemes D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U
local notation "galoisCoefficients" => cmHarrisGeometricGaloisCoefficientDiagram D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

private theorem cmGaloisShiftCompositeComm {B : Type*} [Category B]
    (P : B ⥤ B) {X Y T U : B} {a : X ⟶ Y} {a' : T ⟶ U}
    (b : X ⟶ T) (c : Y ⟶ U) {u : P.obj X ⟶ X} {u' : P.obj T ⟶ T}
    (h : a ≫ c = b ≫ a') (h' : P.map b ≫ u' = u ≫ b) :
    (u ≫ a) ≫ c = P.map b ≫ (u' ≫ a') := by
  rw [Category.assoc, h, ← Category.assoc, ← h', Category.assoc]

/-- The shift acts on exponents and leaves the Galois coordinate fixed. -/
private def cmGaloisShiftProductIndex (k : ℕ) :
    (ℕᵒᵖ × SingleObj Galois) ⥤ (ℕᵒᵖ × SingleObj Galois) :=
  (cmGeometricExponentShift k).prod (𝟭 _)

/-- The reindexed coefficient diagram uses the same fixed scheme action. -/
private def cmGaloisShiftedCoefficients (k : ℕ) :
    CoefficientDiagram Rcoeff coefficientSchemes :=
  CoefficientDiagram.reindex (cmGaloisShiftProductIndex (F := F) k) galoisCoefficients

local notation "shiftedCoefficients" => cmGaloisShiftedCoefficients D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

set_option maxHeartbeats 400000 in
/-- The normalized inclusion respects the combined Galois and exponent arrows. -/
private def cmGaloisShiftCoefficientMap (k : ℕ) :
    galoisCoefficients ⟶ shiftedCoefficients k where
  app i := (shiftInclusion k).app i.1
  comm {i j} a := by
    dsimp only [cmGaloisShiftedCoefficients, CoefficientDiagram.reindex,
      cmGaloisShiftProductIndex, Functor.prod, Functor.id, diagramInverseImage,
      cmGeometricGaloisCoefficientSchemes, cmHarrisGeometricGaloisCoefficientDiagram,
      Quiver.Hom.unop_op]
    change ((coefficientIso a.2).hom.app i.1 ≫ (geometricSystem).map a.1) ≫
        (shiftInclusion k).app j.1 =
      (inverseImage (g a.2) Rcoeff).map ((shiftInclusion k).app i.1) ≫
        ((coefficientIso a.2).hom.app (op (i.1.unop + k)) ≫
          (geometricSystem).map ((cmGeometricExponentShift k).map a.1))
    exact cmGaloisShiftCompositeComm (inverseImage (g a.2) Rcoeff)
      (a := (geometricSystem).map a.1)
      (a' := (geometricSystem).map ((cmGeometricExponentShift k).map a.1))
      (u := (coefficientIso a.2).hom.app i.1)
      (u' := (coefficientIso a.2).hom.app (op (i.1.unop + k)))
      ((shiftInclusion k).app i.1) ((shiftInclusion k).app j.1)
      ((shiftInclusion k).naturality a.1)
      (cmHarrisGeometricCoefficientGaloisIso_shiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid k i.1 a.2)

local notation "shiftCoefficientMap" => cmGaloisShiftCoefficientMap D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

open EtaleDerivedSections EtaleDerivedGlobalPullback

variable [HasDerivedCategory.{wS}
    (ModuleSheaf ((cmGeometricSchemeTower D C preservation composition
      unitCoherence associativity comparison symmetry stability square universality
      dualityNaturality polarizationStability compatibility h htor q).obj U)
        (HarrisCoefficientIntegers K p))]
  [HasDerivedCategory.{wR} (ModuleCat.{0} (HarrisCoefficientIntegers K p))]

local notation "RD" => EtaleDerivedSectionsPlus.derivedSections
  ((geometricSchemes).obj U) Rcoeff
local notation "derivedAction" => cmHarrisGeometricGaloisDerivedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- Shift the original derived action system by addition of `k` to its exponent. -/
def cmHarrisGeometricGaloisDerivedShiftedAction (k : ℕ) :
    ℕᵒᵖ ⥤ Action (DerivedCategory.Plus (ModuleCat Rcoeff)) Galois :=
  cmGeometricExponentShift k ⋙ derivedAction

local notation "derivedShiftedAction" => cmHarrisGeometricGaloisDerivedShiftedAction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

local instance cmGaloisSheafDerivedCategory (i : ℕᵒᵖ × SingleObj Galois) :
    HasDerivedCategory.{wS} (ModuleSheaf ((coefficientSchemes).obj i).unop Rcoeff) :=
  inferInstanceAs (HasDerivedCategory.{wS} (ModuleSheaf ((geometricSchemes).obj U) Rcoeff))

local notation "derivedShiftMap" k =>
  (CoefficientDiagram.derivedActionFunctor (R := Rcoeff) (S := coefficientSchemes)).map
    (shiftCoefficientMap k)

/-- Derived global sections of the original normalized inclusion define
an equivariant morphism of the original inverse systems. -/
def cmHarrisGeometricGaloisDerivedShiftInclusion (k : ℕ) :
    derivedAction ⟶ derivedShiftedAction k :=
  derivedShiftMap k

/-- The reverse equivariant map is the original reduction from exponent `r+k`. -/
def cmHarrisGeometricGaloisDerivedShiftReduction (k : ℕ) :
    derivedShiftedAction k ⟶ derivedAction :=
  cmGeometricExponentReduction derivedAction k

local notation "derivedInclusion" => cmHarrisGeometricGaloisDerivedShiftInclusion D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
local notation "derivedReduction" => cmHarrisGeometricGaloisDerivedShiftReduction D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid

/-- The equivariant inclusion retains exactly the original derived coefficient map. -/
@[simp] theorem cmHarrisGeometricGaloisDerivedShiftInclusion_app_hom
    (k : ℕ) (r : ℕᵒᵖ) :
    ((derivedInclusion k).app r).hom = (RD).map ((shiftInclusion k).app r) := rfl

/-- The equivariant reduction retains exactly the original derived coefficient map. -/
@[simp] theorem cmHarrisGeometricGaloisDerivedShiftReduction_app_hom
    (k : ℕ) (r : ℕᵒᵖ) :
    ((derivedReduction k).app r).hom = (RD).map ((shiftReduction k).app r) :=
  cmHarrisGeometricGaloisDerivedAction_map_hom D C preservation composition unitCoherence associativity comparison symmetry stability square universality dualityNaturality polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
    (homOfLE (Nat.le_add_right r.unop k)).op

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
