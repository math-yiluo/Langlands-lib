import Langlands.Endoscopy.Classification.LateTensorFactor

/-! # Nonnegative coefficients on individual automorphic copies -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
universe g r k

/-- The coefficient of the product of full characters on averaged tests
is real and nonnegative. The occurrences are all in the chosen copy. -/
def LatePositiveFactorStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    [∀ w : FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F X.G (.inr w))]
    {V : Type} [Fintype V] (H : V → LocalGroup.{g})
    [∀ i, SecondCountableTopology (H i).X] [∀ i, (H i).haar.Regular]
    (S : ∀ i, (H i).ComponentChoice)
    {Y : Type k} [Group Y] [MeasurableSpace Y]
    (B : IdentityTensor X H Y) (p : V → FinitePlace F)
    (e : ∀ i, (H i).identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr (p i))),
    B.AtPlaces p e → ∀ (D : HeckeDiscrete X) (a : D.Parts),
    (∀ t, IsTraceClass (D.copyOp a (B.test t))) →
    ∃ (T : ∀ i, (H i).CopyFactor.{g,r} D a (p i) (e i)) (b : ℝ), 0 ≤ b ∧
      ∀ t : ∀ i, (H i).IdentityTest,
        D.character a (B.test fun i => (S i).average (t i)) =
          (b : ℂ) * ∏ i, (H i).theta ((T i).discrete (S i)).label (t i).val

end Langlands.Endoscopy.Classification
