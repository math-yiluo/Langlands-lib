import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFamily
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PureFactors

/-! # Local factors of the separated generators with Haar normalization -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

section
variable {F : Type} [Field F] [NumberField F] (X : HeckeStage F)

/-- All infinite places together with the indicated finite set. -/
abbrev slicePlaces (S : Finset (FinitePlace F)) : Finset (Place F) :=
  (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum S

/-- The prescribed units at finite places and no constraint at infinity. -/
def sliceUnits : ∀ i, Subgroup (PlaceGroupPoints F X.G i)
  | .inl _ => ⊤
  | .inr p => (X.U.K p).toSubgroup

/-- The displayed local tests, extended by subgroup indicators. -/
def sliceFactors (σ : Symmetries F X.G) (S : Finset (FinitePlace F))
    (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i))
    (v : ∀ p : FinitePlace F, X.D.localTests σ (.inr p)) : ∀ i, PlaceGroupPoints F X.G i → ℂ
  | .inl i => (u i).val
  | .inr p => if p ∈ S then (v p).val else fun x => if x ∈ X.U.K p then 1 else 0

end

/-- Construct compatible measures and absorb the global scalar into infinite tests. -/
def SliceFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom], HeckeData.Covers X.U.K →
    ∀ (S₀ : Finset (FinitePlace F)) (m : ∀ i, Measure (PlaceGroupPoints F X.G i)),
      (∀ i ∈ slicePlaces S₀, (m i).IsHaarMeasure) →
      (∃ N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀),
        ∀ i ∈ slicePlaces S₀, N.localMeasure i = m i) ∧
      ∀ (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
        (σ : Symmetries F X.G) (A : SliceFamily X σ S₀) (j : A.J), ∀ b ∈ A.W j,
        ∃ u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i),
          SeparatedTest N (slicePlaces (A.S j)) (A.test j b).val
            (sliceFactors X σ (A.S j) u (A.v j))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
