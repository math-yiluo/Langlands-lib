import Langlands.Endoscopy.Classification.OutsideTensor
import Langlands.Global.AdelicFiniteFactorSplitting
import Langlands.Global.AdelicGroupPolish

/-! # The two adelic splittings for the ordinary comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
universe g k

/-- From adelic coordinates and admissibility of the product with the chosen
square, form the actual tensor for the ordinary comparison. -/
def OutsideCoordinates.adelic {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I : Type} [Fintype I] {H : I → LocalGroup.{g}}
    {Y : Type k} [Group Y] [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    (A : OutsideCoordinates H (Measure.haar : Measure (AdelicGroupPoints F X.G)) ν)
    (hi : ∀ x i, (A.coord x).1 i ∈ (H i).identity) (S : OutsideSpace ν) (u : S.roots)
    (ht : ∀ t, A.tensor t (S.cross u u).val ∈ X.D.space) : IdentityTensor X H Y where
  away := ν
  coordinates := A.coord
  embedding := A.embedding
  volume := A.volume
  identity := hi
  root := u.val
  integrable := S.integrable u
  test t := ⟨_, ht t⟩
  value _ _ := rfl

/-- Split off finitely many actual place groups in identity coordinates,
then split off any disjoint family on the complement. Normalization is
absorbed in Haar measure on the remaining subgroup at each step. -/
def OutsideSplittingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {I : Type} [Fintype I] (j : I ↪ Place F) (H : I → LocalGroup.{g})
    [∀ i, SecondCountableTopology (H i).X]
    (e : ∀ i, PlaceGroupPoints F X.G (j i) ≃ₜ* (H i).identity.toSubgroup),
    (∃ (ν : Measure (finiteFactorComplement F X.G j))
      (A : OutsideCoordinates H (Measure.haar : Measure (AdelicGroupPoints F X.G)) ν),
      ν.IsHaarMeasure ∧
      (∀ x i, (A.coord x).1 i = (e i (atPlace F X.G (j i) x)).val) ∧
      (∀ x, (A.coord x).2 = dropFiniteFactors F X.G j x) ∧
      ∀ i y, (A.coord (ofPlace F X.G (j i) y)).2 = 1) ∧
    ∀ {J : Type} [Fintype J] (l : J ↪ Place F), Disjoint (Set.range j) (Set.range l) →
    ∀ (dg : Measure (finiteFactorComplement F X.G l)) [dg.IsHaarMeasure],
      ∃ (ν : Measure ↥(finiteFactorComplement F X.G l ⊓ finiteFactorComplement F X.G j))
        (A : OutsideCoordinates H dg ν), ν.IsHaarMeasure ∧
        (∀ x i, (A.coord x).1 i = (e i (atPlace F X.G (j i) x.val)).val) ∧
        ∀ x, (A.coord x).2.val = (dropFiniteFactors F X.G j x.val).val

end Langlands.Endoscopy.Classification
