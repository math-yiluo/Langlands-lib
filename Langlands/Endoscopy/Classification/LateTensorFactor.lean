import Langlands.Endoscopy.Classification.IdentityTensor
import Langlands.Endoscopy.Classification.LateCopyFactor

/-! # Product of local characters on a single pointed copy -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
universe g r k

namespace IdentityTensor
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {V : Type} [Fintype V] {H : V → LocalGroup.{g}}
    {Y : Type k} [Group Y] [MeasurableSpace Y]
    (B : IdentityTensor X H Y) (p : V → FinitePlace F)
    (e : ∀ i, (H i).identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr (p i)))

/-- Each variable coordinate is the specified local projection. The remaining
coordinate ignores elements supported at a variable place. -/
structure AtPlaces : Prop where
  injective : Function.Injective p
  local_eq : ∀ z i, (B.coordinates z).1 i =
    ((e i).symm (atPlace F X.G (.inr (p i)) z)).val
  outside : ∀ i y, (B.coordinates (ofPlace F X.G (.inr (p i)) y)).2 = 1

end IdentityTensor

/-- One scalar, independent of all variable tests, and local realizations
in the same copy, before and after the component averages. -/
def LateTensorFactorStatement : Prop :=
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
    ∃ (T : ∀ i, (H i).CopyFactor.{g,r} D a (p i) (e i)) (b : ℂ) (c : V → ℝ),
      (∀ i, (T i).FactorsTrace (S i)) ∧
      (∀ i, c i = 1 ∨ c i = 1 / 2) ∧
      (∀ t, D.character a (B.test t) =
        b * ∏ i, (H i).onIdentity.theta (T i).connected ((H i).inside (t i))) ∧
      ∀ t : ∀ i, (H i).IdentityTest,
        D.character a (B.test fun i => (S i).average (t i)) =
          b * (∏ i, (c i : ℂ)) * ∏ i, (H i).theta ((T i).discrete (S i)).label (t i).val

end Langlands.Endoscopy.Classification
