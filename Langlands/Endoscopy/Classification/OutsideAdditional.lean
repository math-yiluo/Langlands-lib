import Langlands.Endoscopy.Classification.OutsideAdmissible
import Langlands.Endoscopy.Classification.OutsideSpan

/-! # Admissibility after inserting additional finite tests -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Automorphic.GroupSchemeFunctions
namespace Langlands.Endoscopy.Classification
universe g

/-- For the remaining tests check compact support on the twice reduced group,
then smoothness and a Hecke bound after pullback along the two projections. -/
def RemainingTests {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] {ν : Measure Z}
    (r : AdelicGroupPoints F X.G → Z) (T : OutsideSpace ν) : Prop :=
  ∀ b ∈ T.products, HasCompactSupport b.val ∧ IsAdelicSmoothFunction F X.G (b.val ∘ r) ∧
    ∃ c, X.D.HasBound c (b.val ∘ r)

/-- For the ordinary chart with trivial central subgroup, Hecke conditions on
the remaining tests suffice for the full span on the first complement. -/
def OutsideAdditionalStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I J : Type} [Fintype I] [Fintype J] (j : I ↪ Place F) (l : J ↪ Place F),
    Disjoint (Set.range j) (Set.range l) → (∀ i, ∃ v, j i = .inr v) →
    X.D.θ = .refl _ → X.D.X = ⊥ →
    ∀ (H : I → LocalGroup.{g})
      (e : ∀ i, PlaceGroupPoints F X.G (j i) ≃ₜ* (H i).identity.toSubgroup)
      (dg : Measure (finiteFactorComplement F X.G l))
      (ν : Measure ↥(finiteFactorComplement F X.G l ⊓ finiteFactorComplement F X.G j))
      (A : OutsideCoordinates H dg ν),
      (∀ x i, (A.coord x).1 i = (e i (atPlace F X.G (j i) x.val)).val) →
      (∀ x, (A.coord x).2.val = (dropFiniteFactors F X.G j x.val).val) →
      ∀ T : OutsideSpace ν,
      RemainingTests X (fun x => (A.coord (dropFiniteFactors F X.G l x)).2) T →
      ∀ s ∈ A.testSpan T, ComplementaryTest X l s

end Langlands.Endoscopy.Classification
