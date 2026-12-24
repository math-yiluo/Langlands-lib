import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureFactors
import Langlands.Endoscopy.GlobalPacket.Exhaustion.UniformRange
import Langlands.Stabilization.Global.HeckeMultiplicity

/-! # Integrated packet actions on the symmetric Hecke module -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis.OperatorIdeals Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Stabilization.Global Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w a p

section
variable {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (σ : HeckeData.Symmetries F X.G)
    {P : UnitaryFactors.{w} (AdelicGroupPoints F X.G) (Place F)} (R : P.Product)

/-- Integrated action retaining the chosen Hilbert restricted product. -/
structure PacketAction where
  act : X.D.symmetric σ →ₗ[ℂ] (R.V →L[ℂ] R.V)
  integral : ∀ f, Integrates Measure.haar R.ρ f.val (act f)
  traceClass : ∀ f, IsTraceClass (act f)

variable {X σ R}

/-- The same operators as a test action for the ordinary comparison. -/
def PacketAction.toTestAction (B : PacketAction X σ R) :
    TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ) where
  V := R.V
  π := R.ρ
  continuous := R.continuous
  act := B.act
  integrable f y := (B.integral f y).1
  integrated f y := (B.integral f y).2
  traceClass := B.traceClass

end

/-- Construct a trace class action on all symmetric tests from fixed local
range bounds on dense families of separated tests. -/
def PacketActionStatement : Prop :=
  PureFactorsStatement.{w} → UniformRangeStatement.{w,a} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (_ : HeckeDiscrete X) (σ : HeckeData.Symmetries F X.G)
    {U : ∀ i, Subgroup (PlaceGroupPoints F X.G i)} {S : Finset (Place F)}
    (N : AdelicHaarFactors F X.G U S) (P : UnitaryFactors.{w} (AdelicGroupPoints F X.G) (Place F))
    (R : P.Product) (ρ : ∀ i, PlaceGroupPoints F X.G i →* (P.H i →L[ℂ] P.H i)),
    (∀ i g, P.π i g = ρ i (atPlace F X.G i g)) →
    (∃ E : Finset (Place F), ∀ i ∉ E, ∀ k ∈ U i, ρ i k (P.unit i) = P.unit i) →
    ∀ {J : Type p} (A : J → Type a) [∀ j, SeminormedAddCommGroup (A j)] [∀ j, NormedSpace ℂ (A j)]
      (test : ∀ j, A j →ₗ[ℂ] X.D.symmetric σ) (W : ∀ j, Set (A j))
      (T : J → Finset (Place F)) (M : J → ∀ i, Submodule ℂ (P.H i)),
    (∀ j, ∃ C : ℝ, ∀ b, (∫ g, ‖(test j b).val g‖ ∂Measure.haar) ≤ C * ‖b‖) →
    (∀ j, Dense (Submodule.span ℂ (W j) : Set (A j))) →
    Submodule.span ℂ {f | ∃ j b, test j b = f} = ⊤ →
    (∀ j, ∀ i ∈ T j, FiniteDimensional ℂ (M j i)) →
    (∀ j, ∀ b ∈ W j, ∃ (u : ∀ i, PlaceGroupPoints F X.G i → ℂ) (L : ∀ i, P.H i →L[ℂ] P.H i),
      SeparatedTest N (T j) (test j b).val u ∧
      (∀ i, Integrates (N.localMeasure i) (ρ i) (u i) (L i)) ∧
      (∀ i ∈ T j, ∀ y, L i y ∈ M j i) ∧
      (∀ i ∉ T j, L i = 0 ∨ ∀ y, L i y = ⟪P.unit i, y⟫_ℂ • P.unit i)) →
    ∃ B : PacketAction X σ R, ∀ j, ∃ D : A j →L[ℂ] (R.V →L[ℂ] R.V),
      (∀ b, D b = B.act (test j b)) ∧ ∃ K : Submodule ℂ R.V,
        FiniteDimensional ℂ K ∧ ∀ b y, D b y ∈ K

end Langlands.Endoscopy.GlobalPacket.Exhaustion
