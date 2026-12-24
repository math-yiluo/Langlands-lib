import Langlands.GroupScheme.IntegralModel.LieSections
import Langlands.GroupScheme.IntegralModel.GenericPointGroup
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent
import Langlands.Endoscopy.StableOrbit.FixedStabilizer

/-! # Valued extension of the Lie test for an integral model -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.GaloisCocycle
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Counting
open Endoscopy.StableOrbit
universe u

/-- A Lie point in the coordinates of the integral model on the extended field. -/
def lieModelValue {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] {G : GroupScheme (Spec (.of F))} (M : IntegralModel R F G)
    (V : RelativeVector M.group) (W : RelativeVector G)
    (L : Type u) [Field L] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
    (y : cover F L ⟶ W.X) : RingPoint R V.X L :=
  (ringPointBaseChangeEquiv R F L V.X).symm (y ≫ (M.lieGenericIso V W).inv)

private theorem valuationExtension (F L : Type u) [Field F] [Field L]
    [ValuativeRel F] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L] :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
  constructor
  intro x y
  change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
    ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

/-- The generic Lie point, read on the original model, extends over the larger integer ring. -/
def lieIntegralTest {F : Type u} [Field F] [ValuativeRel F]
    {G : GroupScheme (Spec (.of F))} (M : IntegralModel ↥𝒪[F] F G)
    (V : RelativeVector M.group) (W : RelativeVector G)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L] :
    Set (cover F L ⟶ W.X) :=
  letI := valuationExtension F L
  {y | lieModelValue M V W L y ∈ Set.range (RingPoint.changeRing (IsScalarTower.toAlgHom ↥𝒪[F] ↥𝒪[L] L))}

/-- The model coordinates respect the adjoint action. The extended Lie test is
stable under the extended integral subgroup and reflects rational integrality. -/
def LieIntegralTestStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [ValuativeRel F] [ValuativeRel L]
    [Algebra F L] [ValuativeExtension F L]
    {G : GroupScheme (Spec (.of F))} (M : IntegralModel ↥𝒪[F] F G)
    (V : RelativeVector M.group) (W : RelativeVector G),
    letI := valuationExtension F L
    let U := (M.baseChangeValued L).integralPoints.map (baseChangeCoeffEquiv F L G).toMonoidHom
    let D := lieIntegralTest M V W L
    (∀ (g : G.affinePoints (CommAlgCat.of F L)) (y : cover F L ⟶ W.X),
      lieModelValue M V W L (W.adjointAction.act g y) =
        V.adjointAction.act (M.genericPointMulEquiv L g) (lieModelValue M V W L y)) ∧
    (∀ g ∈ U, ∀ y ∈ D, W.adjointAction.act g y ∈ D) ∧
    ∀ z, (fixedSection L z).val ∈ D ↔ z ∈ M.integralLiePoints V W

end Langlands.Ngo.Counting
