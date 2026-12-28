import Langlands.Endoscopy.Classification.IdentityFactors
import Langlands.Endoscopy.Classification.HeckeSquares
import Mathlib.MeasureTheory.Integral.Pi

/-! # Product tests in a decomposition of the ordinary adelic measure -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
universe g k

/-- Restrict the chosen measure without renormalizing the local convolution. -/
def LocalGroup.identityMeasure (H : LocalGroup.{g}) : Measure H.X :=
  H.haar.restrict H.identity

variable {E : Type} [Field E] [NumberField E] (X : HeckeStage E)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type} [Fintype V] (H : V → LocalGroup.{g})
    {Y : Type k} [Group Y] [MeasurableSpace Y]

/-- A multiplicative measurable embedding of the adelic points into local
coordinates and a remaining factor, with the actual pushforward measure. -/
structure IdentityTensor (Y : Type k) [Group Y] [MeasurableSpace Y] where
  away : Measure Y
  [sigma : SigmaFinite away]
  coordinates : AdelicGroupPoints E X.G →* ((∀ v, (H v).X) × Y)
  embedding : MeasurableEmbedding coordinates
  volume : MeasurePreserving coordinates Measure.haar
    ((Measure.pi fun v => (H v).identityMeasure).prod away)
  identity : ∀ x v, (coordinates x).1 v ∈ (H v).identity
  root : Y → ℂ
  integrable : Integrable root away
  test : (∀ v, (H v).IdentityTest) → X.D.space
  value : ∀ t x, (test t).val x = (∏ v, (t v).val ((coordinates x).1 v)) *
    ∫ y, conj (root y⁻¹) * root (y⁻¹ * (coordinates x).2) ∂away

attribute [instance] IdentityTensor.sigma

/-- The product test map is separately additive and carries tuples of
symmetrized local squares to the adelic sum of squares. -/
def IdentityTensorStatement : Prop :=
  ∀ {E : Type} [Field E] [NumberField E] (X : HeckeStage E)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type} [Fintype V] (H : V → LocalGroup.{g})
    [∀ v, SigmaFinite (H v).haar] [∀ v, (H v).haar.IsMulRightInvariant]
    {Y : Type k} [Group Y] [MeasurableSpace Y] (A : IdentityTensor X H Y),
    LocalGroup.AdditiveProduct H A.test ∧
    ∀ t, (∀ v, (H v).IsIdentitySquare (t v)) → A.test t ∈ adelicSquares X

end Langlands.Endoscopy.Classification
