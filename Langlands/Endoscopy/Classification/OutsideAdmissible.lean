import Langlands.Endoscopy.Classification.OutsideSplitting

/-! # Inserting the finite packet tests in an ordinary Hecke space -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Automorphic.GroupSchemeFunctions
namespace Langlands.Endoscopy.Classification
universe g

/-- A complementary test is compactly supported on the complement. Its pullback
has the required smoothness, central transformation and Hecke bound. -/
def ComplementaryTest {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    {I : Type} [Fintype I] (j : I ↪ Place F) (s : finiteFactorComplement F X.G j → ℂ) : Prop :=
  let f := s ∘ dropFiniteFactors F X.G j
  HasCompactSupport s ∧ IsAdelicSmoothFunction F X.G f ∧
    (∀ x, ∀ z : X.D.X, f (x * z.val) = f x * ((X.D.χ z)⁻¹ : ℂˣ).val) ∧
    ∃ b, X.D.HasBound b f

/-- Assume the ordinary chart and a central subgroup with trivial components
at the selected finite places. Multiplication by the finite packet tests
gives a global Hecke function. -/
def OutsideAdmissibleStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I : Type} [Fintype I] (j : I ↪ Place F), (∀ i, ∃ v, j i = .inr v) →
    X.D.θ = .refl _ → X.D.X ≤ finiteFactorComplement F X.G j →
    ∀ (H : I → LocalGroup.{g})
      (e : ∀ i, PlaceGroupPoints F X.G (j i) ≃ₜ* (H i).identity.toSubgroup)
      (ν : Measure (finiteFactorComplement F X.G j))
      (A : OutsideCoordinates H (Measure.haar : Measure (AdelicGroupPoints F X.G)) ν),
      (∀ x i, (A.coord x).1 i = (e i (atPlace F X.G (j i) x)).val) →
      (∀ x, (A.coord x).2 = dropFiniteFactors F X.G j x) →
      ∀ s, ComplementaryTest X j s → ∀ t, A.tensor t s ∈ X.D.space

end Langlands.Endoscopy.Classification
