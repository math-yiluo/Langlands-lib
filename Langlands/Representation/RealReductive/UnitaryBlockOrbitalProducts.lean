import Langlands.Representation.RealReductive.UnitaryBlockSingletonCoordinates
import Langlands.Representation.RealReductive.UnitaryProductBlockFactors
import Langlands.Representation.RealReductive.UnitaryRankTwoNormalOrbital
import Mathlib.MeasureTheory.Integral.Pi

/-! # Product tests for block unitary orbital integrals -/

noncomputable section

open Langlands.Shimura MeasureTheory MeasureTheory.Measure
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.RealReductive

private local instance (m s : ℕ) : MeasurableSpace (signatureUnitary m s) := borel _
private local instance (m s : ℕ) : BorelSpace (signatureUnitary m s) := ⟨rfl⟩

/-- The trace-normalized signature measure in singleton product coordinates. -/
def unitarySingletonTraceHaar (m s : ℕ) :
    Measure (productUnitaryGroup PUnit.{1} m (fun _ ↦ s)) :=
  unitaryLieFactorProductMeasure (fun _ : PUnit.{1} ↦ s) (fun _ ↦ signatureTraceHaar m s)

instance isHaarMeasure_unitarySingletonTraceHaar (m s : ℕ) :
    (unitarySingletonTraceHaar m s).IsHaarMeasure :=
  isHaarMeasure_unitaryLieFactorProductMeasure (fun _ : PUnit.{1} ↦ s) _

variable {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "B" => UnitaryBlockIndex a
local notation "k" b:max => unitaryDiagonalBlockRank a b
local notation "s" b:max => unitaryClusterSignature (a b.1) (p b.1) b.2
local notation "One" => (PUnit : Type)
local notation "A" b:max => ProductMatrices One (k b)

/-- Transport the product of the trace-normalized signature measures to the block group. -/
def unitaryBlockTraceHaar : Measure (unitaryProductBlockAdjoint a p).unitary :=
  unitaryBlockFactorProductMeasure a p (fun b ↦ signatureTraceHaar (k b) (s b))

instance isHaarMeasure_unitaryBlockTraceHaar : (unitaryBlockTraceHaar a p).IsHaarMeasure :=
  isHaarMeasure_unitaryBlockFactorProductMeasure a p _

instance isMulRightInvariant_unitaryBlockTraceHaar :
    (unitaryBlockTraceHaar a p).IsMulRightInvariant :=
  isMulRightInvariant_unitaryBlockFactorProductMeasure a p _

/-- Weight the block Lie orbital integral by the product of the block linear Vandermondes. -/
def unitaryBlockWeightedLieOrbital
    (η : Measure (unitaryProductBlockAdjoint a p).unitary)
    (F : UnitaryProductBlockMatrices a → ℂ) (x : UnitaryBlockAngles a) : ℂ :=
  unitaryBlockLinearVandermonde a x * unitaryBlockLieOrbitalIntegral a η F x

theorem unitaryBlockLieOrbitalIntegral_prod_singleton
    (F : ∀ b : B, A b → ℂ) (x : UnitaryBlockAngles a) :
    unitaryBlockLieOrbitalIntegral a (unitaryBlockTraceHaar a p)
        (fun Y ↦ ∏ b, F b (unitaryBlockSingletonMatrixEquiv a Y b)) x =
      ∏ b, unitaryLieTorusOrbitGroupIntegral (unitarySingletonTraceHaar (k b) (s b))
        (F b) (unitaryBlockSingletonAngleEquiv a x b) := by
  rw [unitaryBlockTraceHaar, unitaryBlockLieOrbitalIntegral_eq_factorProductIntegral]
  simp_rw [unitarySingletonTraceHaar,
    unitaryLieTorusOrbitGroupIntegral_signatureTraceHaar_singleton]
  let f (b : B) (g : UnitaryBlockFactor a p b) :=
    F b (fun _ ↦ (g⁻¹).val.val * unitaryBlockAngleMatrices a x b.1 b.2 * g.val.val)
  exact integral_fintype_prod_eq_prod f

theorem unitaryBlockWeightedLieOrbital_prod_singleton
    (F : ∀ b : B, A b → ℂ) (x : UnitaryBlockAngles a) :
    unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
        (fun Y ↦ ∏ b, F b (unitaryBlockSingletonMatrixEquiv a Y b)) x =
      ∏ b, unitaryWeightedLieOrbital (unitarySingletonTraceHaar (k b) (s b))
        (F b) (unitaryBlockSingletonAngleEquiv a x b) := by
  simp_rw [unitaryBlockWeightedLieOrbital, unitaryBlockLinearVandermonde_eq_prod_singleton,
    unitaryBlockLieOrbitalIntegral_prod_singleton, unitaryWeightedLieOrbital, Finset.prod_mul_distrib]

variable [DecidableEq ι]

/-- For a separated test, the collision derivative factors into the full
collision derivatives of the singleton orbital integrals. -/
theorem unitaryBlockCollisionDerivative_weighted_prod_singleton
    (F : ∀ b : B, A b → ℂ) (hF : ∀ b, ContDiff ℝ ∞ (F b))
    (hS : ∀ b, HasCompactSupport (F b))
    {x : UnitaryBlockAngles a} (hx : unitaryBlockLinearVandermonde a x ≠ 0) :
    unitaryBlockCollisionDerivative a
      (unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
        (fun Y ↦ ∏ b, F b (unitaryBlockSingletonMatrixEquiv a Y b))) x =
      ∏ b, collisionDerivative PUnit.{1} (k b) 0
        (unitaryWeightedLieOrbital (unitarySingletonTraceHaar (k b) (s b)) (F b))
        (unitaryBlockSingletonAngleEquiv a x b) := by
  let f (b : B) :=
    unitaryWeightedLieOrbital (unitarySingletonTraceHaar (k b) (s b)) (F b)
  have hfactor : unitaryBlockWeightedLieOrbital a p (unitaryBlockTraceHaar a p)
      (fun Y ↦ ∏ b, F b (unitaryBlockSingletonMatrixEquiv a Y b)) =
      fun y ↦ ∏ b, f b (unitaryBlockSingletonAngleEquiv a y b) :=
    funext (unitaryBlockWeightedLieOrbital_prod_singleton a p F)
  rw [hfactor]
  apply unitaryBlockCollisionDerivative_eq_prod_singleton a
    (fun _ ↦ isOpen_unitaryLieRegularAngles)
  · intro b y hy
    exact (contDiffAt_unitaryWeightedLieOrbital _ (hF b) (hS b) hy).contDiffWithinAt
  · exact (unitaryBlockLinearVandermonde_ne_zero_iff a x).mp hx

end Langlands.RealReductive
