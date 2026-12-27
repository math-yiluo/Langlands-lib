import Langlands.Endoscopy.Weighted.IntegralChamberHeights
import Langlands.Endoscopy.Weighted.WholeLeviBlocks

/-! # Integral heights of the full products in the endoscopic comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InvariantCut
open scoped ValuativeRel
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

variable {Γ : Type v} [Group Γ] {D : BasedDatum.{a,b,c}}
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

namespace InvariantCut
variable {h : InvariantCut σ M} {hd : LeviDirections σ M} {he : InvariantFrame σ e}
  {T : LeviRootRow (h.fixedSpaces e) ⊤}

abbrev IntegralRow (B : LeviBlock.{w,x,y} T) : Prop :=
  IntegralHeights (e := e) (σ := σ) (M := M) B.block

theorem integralRow_point (T : LeviRootRow (h.fixedSpaces e) ⊤) (z : ℂ) :
    IntegralRow (LeviBlock.point.{w,x,y} T z) :=
  fun _ _ _ => ⟨0, map_zero _⟩

theorem IntegralRow.product {B C : LeviBlock.{w,x,y} T} (hB : IntegralRow B)
    (hC : IntegralRow C) (ht : LeviBlock.HasRows T) : IntegralRow (B.product C ht) :=
  IntegralHeights.product hB hC

end InvariantCut

abbrev InducedBlocks.WholeIntegral {R : Node S} (I : InducedBlocks.{u,x,y} ρ R e) : Prop :=
  IntegralRow I.wholeBlock

variable [Finite Γ] {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace RootInduction.LocalData
variable {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}

/-- Integrality for every row whose whole product occurs in a trace. -/
structure PeelBlocks.IntegralProducts (T : L.PeelBlocks.{u,x,y} hd hc he)
    (b : RegularParameter π ρ S) : Prop where
  original : IntegralRow (T.originalBlock b)
  induced : ∀ N R hr, ((T.family b).row N R hr).WholeIntegral

namespace Auxiliary

/-- Simultaneous integrality before adjoining the retained place. -/
structure IntegralRows (Y : L.Auxiliary.{u,x,y} hw hg hc he) : Prop where
  original : IntegralRow Y.remove
  induced : ∀ j, IntegralRow (Y.induced j)
  lower : ∀ N hn R hr, IntegralRow (Y.lower N hn R hr)

theorem integralRows_point (z : ℂ) : (point.{u,x,y} L hw hg hc he z).IntegralRows :=
  ⟨integralRow_point _ z, fun _ => integralRow_point _ z, fun _ _ _ _ => integralRow_point _ z⟩

variable {X Y : L.Auxiliary.{u,x,y} hw hg hc he}

theorem IntegralRows.product (hX : X.IntegralRows) (hY : Y.IntegralRows) :
    (X.product Y).IntegralRows :=
  ⟨hX.original.product hY.original (L.C.invariantCut.hasRows _ _),
    fun j => (hX.induced j).product (hY.induced j) ((L.Ci j).invariantCut.hasRows _ _),
    fun N hn R hr => (hX.lower N hn R hr).product (hY.lower N hn R hr)
      ((L.lowerModel hw hg hc N R hr).C.invariantCut.hasRows _ _)⟩

theorem integralRows_productList (Ys : List (L.Auxiliary.{u,x,y} hw hg hc he))
    (hs : ∀ Y ∈ X :: Ys, Y.IntegralRows) : (X.productList Ys).IntegralRows := by
  induction Ys generalizing X with
  | nil => exact hs X List.mem_cons_self
  | cons Y Ys ih =>
    exact (hs X List.mem_cons_self).product (ih (X := Y) fun Z hz => hs Z (List.mem_cons_of_mem _ hz))

theorem IntegralRows.products (hX : X.IntegralRows) (h : L.U.Normalized)
    (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S) :
    (X.blocks h hi).IntegralProducts b := by
  constructor
  · exact IntegralHeights.product
      (L.U.integralHeights_localBlock he (E.image b) (L.character b)) hX.original
  · intro N R hr
    simp only [PeelBlocks.family]
    split
    · rename_i hn
      let i : E.Row := ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
      exact IntegralHeights.product
        ((L.Ui i).integralHeights_localBlock (he.induced E A i) ((A i).restrict.map b) (fun _ => 1))
        (hX.induced i)
    · rename_i hn
      let B := L.lowerModel hw hg hc N R hr
      exact IntegralHeights.product (B.U.integralHeights_localBlock
        (B.datum.invariant (he.twist E)) (B.datum.restrict.map b) (fun _ => 1)) (hX.lower N hn R hr)

end Auxiliary

namespace LocalFactor
variable (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)

theorem integralRows_auxiliary : (W.auxiliary he).IntegralRows := by
  have h := W.represents he
  constructor
  · unfold IntegralRow
    rw [h.original]
    exact LocalLieFamily.integralHeights_globalBlock _ _ _ _ he _ _
  · intro j
    unfold IntegralRow
    rw [h.induced j]
    exact LocalLieFamily.integralHeights_globalBlock _ _ _ _ (he.induced E A j) _ _
  · intro N hn R hr
    unfold IntegralRow
    rw [h.lower N hn R hr]
    let B := L.lowerModel hw hg hc N R hr
    exact LocalLieFamily.integralHeights_globalBlock _ _ _ _ (B.datum.invariant (he.twist E)) _ _

theorem integralRows_product (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) :
    (product he Ws).IntegralRows := by
  cases Ws with
  | nil => exact Auxiliary.integralRows_point 1
  | cons W Ws =>
    apply Auxiliary.integralRows_productList
    intro Y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact W.integralRows_auxiliary he
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp hy
    exact X.integralRows_auxiliary he

theorem integralProducts (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S) :
    ((product he Ws).blocks h hi).IntegralProducts b :=
  (integralRows_product he Ws).products h hi b

end LocalFactor
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
