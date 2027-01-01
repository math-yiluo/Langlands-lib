import Langlands.Endoscopy.Classification.OutsideAdditional
import Langlands.Endoscopy.Classification.OutsideEvaluation

/-! # The complementary test space and product distributions after two finite splittings -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.GroupScheme
namespace Langlands.Endoscopy.Classification
universe g

/-- The residual group is the subgroup with both sets of components trivial. -/
abbrev RemainingGroup {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    {I J : Type} (j : I ↪ Place F) (l : J ↪ Place F) :=
  (finiteFactorComplement F X.G l ⊓ finiteFactorComplement F X.G j)

/-- For fixed local charts and first complementary Haar measure, choose
coordinates independently of all tests and local distributions. -/
structure RemainingCoordinates {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I J : Type} [Fintype I] [Fintype J] (j : I ↪ Place F) (l : J ↪ Place F)
    (H : I → LocalGroup.{g})
    (e : ∀ i, PlaceGroupPoints F X.G (j i) ≃ₜ* (H i).identity.toSubgroup)
    (dg : Measure (finiteFactorComplement F X.G l)) where
  ν : Measure (RemainingGroup X j l)
  [haar : ν.IsHaarMeasure]
  [sigma : SigmaFinite ν]
  [inv : ν.IsInvInvariant]
  A : OutsideCoordinates H dg ν
  first : ∀ x i, (A.coord x).1 i = (e i (atPlace F X.G (j i) x.val)).val
  last : ∀ x, (A.coord x).2.val = (dropFiniteFactors F X.G j x.val).val
  covers : A.Covers
  space : ∀ T : OutsideSpace ν,
    RemainingTests X (fun x => (A.coord (dropFiniteFactors F X.G l x)).2) T →
    ∃ S : OutsideSpace dg, S.roots = A.rootSpan T ∧ S.tests = A.testSpan T ∧
      (∀ s : S.tests, ComplementaryTest X l s.val) ∧ (∀ U, A.Admits S T U) ∧
      ∀ (D : ∀ i, (H i).IdentityTest → ℂ) (L : T.tests →ₗ[ℂ] ℂ),
        (∀ i, (H i).LinearValue (D i)) → ∃! Λ, A.Evaluates S T Λ D L

attribute [instance] RemainingCoordinates.haar RemainingCoordinates.sigma RemainingCoordinates.inv

/-- Construct the second splitting with inversion-invariant measure and its
admissible spaces and product functionals in the connected reductive case. -/
def OutsideRemainderStatement : Prop :=
  OutsideSplittingStatement.{g} → OutsideSpanStatement.{g,0,0} →
  OutsideAdditionalStatement.{g} → OutsideEvaluationStatement.{g,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I J : Type} [Fintype I] [Fintype J] (j : I ↪ Place F) (l : J ↪ Place F),
    Disjoint (Set.range j) (Set.range l) → (∀ i, ∃ v, j i = .inr v) →
    IsConnectedReductive X.G → X.D.θ = .refl _ → X.D.X = ⊥ →
    ∀ (H : I → LocalGroup.{g}) [∀ i, SecondCountableTopology (H i).X]
      (e : ∀ i, PlaceGroupPoints F X.G (j i) ≃ₜ* (H i).identity.toSubgroup)
      (dg : Measure (finiteFactorComplement F X.G l)) [dg.IsHaarMeasure],
      Nonempty (RemainingCoordinates X j l H e dg)

end Langlands.Endoscopy.Classification
