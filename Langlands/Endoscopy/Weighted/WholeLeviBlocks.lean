import Langlands.Endoscopy.Weighted.DecomposedMeasurability

/-! # The measured Levi blocks on the full set of places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RationalLie InvariantCut
open scoped ValuativeRel
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] {D : BasedDatum.{a,b,c}} {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M} {R : Node S} {Place : Type*}

namespace InducedBlocks
variable (I : InducedBlocks.{u,x,y} ρ R e)

/-- The product before evaluating at the top Levi of an induced row. -/
def wholeBlock := I.keep.product I.remove (I.directions.cut.hasRows I.directions I.invariant)

abbrev WholeMeasurable [MeasurableSpace V] : Prop := I.wholeBlock.MeasurableDifferences

theorem value_whole (P : PlacePartition Place) : I.value P P.whole = I.wholeBlock.value ⊤ := by
  simp only [value, InvariantCut.blockValues, PlacePartition.assemble_whole, wholeBlock]
end InducedBlocks

theorem InducedBlockFamily.values_whole {h : InvariantCut σ M}
    (I : InducedBlockFamily.{u,x,y} h E e) (he : InvariantFrame σ e) (P : PlacePartition Place)
    {N : h.Interval} (hr : (h.cuts E).Admits N R) :
    I.values P P.whole R = (I.row N R hr).wholeBlock.value ⊤ :=
  (I.values_at he P hr P.whole).trans (InducedBlocks.value_whole _ P)

variable [Finite Γ] {A : InducedDiagram E} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ}
  {L : E.LocalData A π e} {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}

namespace RootInduction.LocalData
namespace PeelBlocks
variable (T : L.PeelBlocks.{u,x,y} hd hc he) (b : RegularParameter π ρ S)

/-- The product carrying all faces of the original row. Its density includes the
character at the retained place and the prescribed auxiliary densities. -/
def originalBlock :=
  (L.U.leviBlock T.pinning hd he (E.image b) (L.character b)).product T.remove (hd.cut.hasRows hd he)

theorem original_whole (P : PlacePartition Place) (N : hd.cut.Interval) :
    T.original b P P.whole N = (T.originalBlock b).value N := by
  simp only [original, InvariantCut.blockValues, PlacePartition.assemble_whole, originalBlock]

/-- Measurability of densities and chamber differences on every product entering
an ordinary count. -/
structure MeasurableProducts [MeasurableSpace V] : Prop where
  original : (T.originalBlock b).MeasurableDifferences
  induced : ∀ N R hr, ((T.family b).row N R hr).WholeMeasurable
end PeelBlocks

variable {p : ℕ} [Fact p.Prime] [CharP F p] {hw : ¬ p ∣ Nat.card D.datum.weylGroup}
  {hg : ¬ p ∣ Nat.card Γ} [MeasurableSpace V] [BorelSpace V]
  (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S)

theorem Auxiliary.MeasurableDifferences.products {X : L.Auxiliary.{u,x,y} hw hg hc he}
    (hX : X.MeasurableDifferences) : (X.blocks h hi).MeasurableProducts b := by
  constructor
  · exact HeightBlock.MeasurableDifferences.product
      (L.U.measurableDifferences_localBlock (E.image b) (L.character b)) hX.original
  · intro N R hr
    simp only [PeelBlocks.family]
    split
    · rename_i hn
      let i : E.Row := ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
      exact HeightBlock.MeasurableDifferences.product
        ((L.Ui i).measurableDifferences_localBlock ((A i).restrict.map b) (fun _ => 1)) (hX.induced i)
    · rename_i hn
      let B := L.lowerModel hw hg hc N R hr
      exact HeightBlock.MeasurableDifferences.product
        (B.U.measurableDifferences_localBlock (B.datum.restrict.map b) (fun _ => 1))
        (hX.lower N hn R hr)

theorem LocalFactor.measurableProducts (he : InvariantFrame σ e)
    (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) : ((product he Ws).blocks h hi).MeasurableProducts b :=
  (measurableDifferences_product he Ws).products h hi b

end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
