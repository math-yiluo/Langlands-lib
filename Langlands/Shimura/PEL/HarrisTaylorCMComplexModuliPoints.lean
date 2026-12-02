import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs
import Langlands.Shimura.PEL.HarrisTaylorCMDivisionCriteria
import Langlands.AlgebraicGeometry.PointTopology.AffineChartWeilRestrictionTensorTopology
import Mathlib.Algebra.Module.Torsion.Field

/-! # Complex points and the represented Harris CM moduli problem -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.PointTopology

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

variable (preservation : pullbackTensorComparisonIsIsoStatement.{0})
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
local notation "chosen" => chosenCMLevelRepresentation D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "overTower" => representedCMOverTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
set_option hygiene false in
local notation "baseTower" => representedCMBaseTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor chosen
set_option hygiene false in
local notation "moduli" => smallLevelClassPresheafTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor
set_option hygiene false in
local notation "geomPoints" => cmHarrisSchemeComplexPoints D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "geomTopology" => cmHarrisSchemeComplexTopology D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q
set_option hygiene false in
local notation "geomMap" => cmHarrisSchemeComplexMap D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q

/-- The embedding of the CM type at the distinguished real place extends to the
algebraic closure of the CM field. -/
def cmHarrisComplexEmbedding : AlgebraicClosure F →+* ℂ :=
  letI : Algebra F ℂ := (harrisCMSection E (algebraMap L F) τ₀ C.distinguished).toAlgebra
  letI : Module.IsTorsionFree F ℂ := DivisionSemiring.to_moduleIsTorsionFree
  (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := ℂ)).toRingHom

omit [IsCMField F] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ F A] in
@[simp]
theorem cmHarrisComplexEmbedding_comp :
    (cmHarrisComplexEmbedding D C).comp (algebraMap F (AlgebraicClosure F)) =
      harrisCMSection E (algebraMap L F) τ₀ C.distinguished := by
  let : Algebra F ℂ := (harrisCMSection E (algebraMap L F) τ₀ C.distinguished).toAlgebra
  let : Module.IsTorsionFree F ℂ := DivisionSemiring.to_moduleIsTorsionFree
  ext a
  exact (IsAlgClosed.lift (R := F) (S := AlgebraicClosure F) (M := ℂ)).commutes a

variable (φ : AlgebraicClosure F →+* ℂ)

local notation "restrictEmbedding" => φ.comp (algebraMap F (AlgebraicClosure F))

/-- The actual moduli test `Spec ℂ`, with the structure map given by the
restriction of the embedding used for complex points of the geometric tower. -/
def cmHarrisComplexTest := specTest D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality ℂ
  (Spec.map (CommRingCat.ofHom restrictEmbedding))

set_option hygiene false in
local notation "complexTest" => cmHarrisComplexTest D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality φ

/-- Restricting the scalar action to the original CM field identifies the two
spaces of complex points via the first projection of the geometric level. -/
def cmHarrisComplexPointsOverHomeomorph (V : SmallCMLevel D) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    letI : TopologicalSpace (RingPoint F ((overTower).obj V) ℂ) :=
      schemePointTopology F ((overTower).obj V) ℂ
    letI : TopologicalSpace (geomPoints φ V) := geomTopology φ V
    geomPoints φ V ≃ₜ RingPoint F ((overTower).obj V) ℂ := by
  letI : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
  letI : IsScalarTower F (AlgebraicClosure F) ℂ := IsScalarTower.of_algebraMap_eq' rfl
  let X := (overTower).obj V
  let Y := ringBaseChange F (AlgebraicClosure F) X
  letI : TopologicalSpace (RingPoint F X ℂ) := schemePointTopology F X ℂ
  letI : TopologicalSpace (RingPoint (AlgebraicClosure F) Y ℂ) :=
    schemePointTopology (AlgebraicClosure F) Y ℂ
  change RingPoint (AlgebraicClosure F) Y ℂ ≃ₜ RingPoint F X ℂ
  let e := ringPointBaseChangeEquiv F (AlgebraicClosure F) ℂ X
  exact {
    toEquiv := e.symm
    continuous_toFun := e.continuous_symm_iff.mpr
      (isOpenMap_schemePointBaseChangeEquiv F (AlgebraicClosure F) ℂ X)
    continuous_invFun := continuous_schemePointBaseChangeEquiv F (AlgebraicClosure F) ℂ X }

set_option hygiene false in
local notation "overHomeomorph" => cmHarrisComplexPointsOverHomeomorph D C preservation
  composition unitCoherence associativity comparison symmetry stability square universality
  dualityNaturality polarizationStability compatibility h htor q φ

/-- Projection from a geometric level commutes with the original transporter map. -/
theorem cmHarrisComplexPointsOverHomeomorph_map {V V' : SmallCMLevel D}
    (f : V ⟶ V') (p : geomPoints φ V) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    overHomeomorph V' (geomMap φ f p) = overHomeomorph V p ≫ (overTower).map f := by
  let : Algebra (AlgebraicClosure F) ℂ := φ.toAlgebra
  let : Algebra F ℂ := (restrictEmbedding).toAlgebra
  let : IsScalarTower F (AlgebraicClosure F) ℂ := IsScalarTower.of_algebraMap_eq' rfl
  have compare (W : SmallCMLevel D) (x : geomPoints φ W) :
      overHomeomorph W x =
        (ringPointBaseChangeEquiv F (AlgebraicClosure F) ℂ ((overTower).obj W)).symm x :=
    rfl
  simp only [compare, cmHarrisSchemeComplexMap]
  apply (ringPointBaseChangeEquiv F (AlgebraicClosure F) ℂ ((overTower).obj V')).injective
  rw [Equiv.apply_symm_apply, ringPointBaseChangeEquiv_natural, Equiv.apply_symm_apply]
  rfl

/-- The point maps are exactly the morphisms between the two admissible bases. -/
private def complexTestHomEquiv (V : SmallCMLevel D) :
    letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
    RingPoint F ((overTower).obj V) ℂ ≃ (complexTest ⟶ (baseTower).obj V) where
  toFun p := ObjectProperty.homMk p
  invFun p := p.hom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluating the represented presheaf at `Spec ℂ` identifies the actual
geometric complex points with the normalized CM moduli classes. -/
def cmHarrisComplexModuliEquiv (V : SmallCMLevel D) :
    geomPoints φ V ≃ ((moduli).obj V).obj (op complexTest) := by
  letI : Algebra F ℂ := (restrictEmbedding).toAlgebra
  letI : TopologicalSpace (RingPoint F ((overTower).obj V) ℂ) :=
    schemePointTopology F ((overTower).obj V) ℂ
  letI : TopologicalSpace (geomPoints φ V) := geomTopology φ V
  exact (overHomeomorph V).toEquiv.trans
    ((complexTestHomEquiv D C preservation composition unitCoherence associativity
      comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q φ V).trans
      (Equiv.ulift.symm.trans (((chosen V).represents.app (op complexTest)).toEquiv)))

/-- The moduli interpretation uses exactly the original level and Hecke maps. -/
theorem cmHarrisComplexModuliEquiv_map {V V' : SmallCMLevel D}
    (f : V ⟶ V') (p : geomPoints φ V) :
    cmHarrisComplexModuliEquiv D C preservation composition unitCoherence associativity
        comparison symmetry stability square universality dualityNaturality polarizationStability
        compatibility h htor q φ V' (geomMap φ f p) =
      ((moduli).map f).app (op complexTest)
        (cmHarrisComplexModuliEquiv D C preservation composition unitCoherence associativity
          comparison symmetry stability square universality dualityNaturality polarizationStability
          compatibility h htor q φ V p) := by
  let : Algebra F ℂ := (restrictEmbedding).toAlgebra
  change (chosen V').represents.hom.app (op complexTest)
      (ULift.up (ObjectProperty.homMk (overHomeomorph V' (geomMap φ f p)))) =
    ((moduli).map f).app (op complexTest)
      ((chosen V).represents.hom.app (op complexTest)
        (ULift.up (ObjectProperty.homMk (overHomeomorph V p))))
  rw [cmHarrisComplexPointsOverHomeomorph_map]
  exact representedCMBaseTower_map_classes D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor chosen f complexTest
      (ObjectProperty.homMk (overHomeomorph V p))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
