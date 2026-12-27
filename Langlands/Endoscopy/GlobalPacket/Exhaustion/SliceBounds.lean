import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFactors

/-! # Individual left translation bounds for normalized separated factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion

/-- The part of the infinite compact group supported at a single place. -/
def sliceCompact {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    (i : NumberField.InfinitePlace F) : Subgroup (PlaceGroupPoints F X.G (.inl i)) :=
  (X.D.K.map (ofInfinite F X.G).toMonoidHom).comap (ofPlace F X.G (.inl i))

/-- For a fixed global bound, the individual factors of all nonzero separated
presentations have common left coefficient bounds at infinity and a common
left level at every displayed finite place. -/
def SliceBoundsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom] (_ : HeckeDiscrete X) (σ : Symmetries F X.G)
    {S₀ : Finset (FinitePlace F)} (N : AdelicHaarFactors F X.G (sliceUnits X) (slicePlaces S₀))
    (b : X.D.Bound),
    (∀ i, IsCompact (sliceCompact X i : Set (PlaceGroupPoints F X.G (.inl i)))) ∧
    ∃ (V : ∀ i, Submodule ℂ (sliceCompact X i → ℂ))
      (W : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F X.G (.inr p))),
    (∀ i, FiniteDimensional ℂ (V i)) ∧
    ∀ (T : Finset (Place F)) (f : X.D.symmetric σ) (u : ∀ i, PlaceGroupPoints F X.G i → ℂ),
      f ≠ 0 → X.D.HasBound b f.val → SeparatedTest N T f.val u →
      (∀ i ∈ T, Continuous (u i) ∧ HasCompactSupport (u i)) ∧
      (∀ i, Sum.inl i ∈ T → ∀ x, (fun k : sliceCompact X i => u (.inl i) (k.val⁻¹ * x)) ∈ V i) ∧
      (∀ p, Sum.inr p ∈ T → ∀ k ∈ W p, ∀ x, u (.inr p) (k * x) = u (.inr p) x)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
