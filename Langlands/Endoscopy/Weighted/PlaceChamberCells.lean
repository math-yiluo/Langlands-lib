import Langlands.Endoscopy.Weighted.LocalChamberCells
import Langlands.Endoscopy.Weighted.IntegralPlaceProducts

/-! # Finite chamber cells for products over places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InvariantCut
open scoped ValuativeRel
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000

namespace LeviBlock
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {D : LeviSpaces ι V} {T : LeviRootRow D ⊤}

abbrev Cells (B : LeviBlock.{w,x,y} T) := B.block.ChamberCells T.R

def cellsPoint (T : LeviRootRow D ⊤) (z : ℂ) : (point.{w,x,y} T z).Cells :=
  HeightBlock.ChamberCells.point _ _ z

def Cells.product {B : LeviBlock.{w,x,y} T} {C : LeviBlock.{w,u,t} T}
    (A : B.Cells) (F : C.Cells) (ht : HasRows T) : (B.product C ht).Cells :=
  HeightBlock.ChamberCells.product A F C.admissible.sfinite
end LeviBlock

variable {Γ : Type v} [Group Γ] {D : BasedDatum.{a,b,c}}
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

abbrev InducedBlocks.WholeCells {R : Node S} (I : InducedBlocks.{u,x,y} ρ R e) :=
  I.wholeBlock.Cells

variable [Finite Γ] {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace RootInduction.LocalData
variable {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}


/-- Simultaneous cell decompositions of the products used in the twisted counts. -/
structure PeelBlocks.Cells (T : L.PeelBlocks.{u,x,y} hd hc he)
    (b : RegularParameter π ρ S) where
  original : (T.originalBlock b).Cells
  induced : ∀ N R hr, ((T.family b).row N R hr).WholeCells

namespace Auxiliary

structure Cells (Y : L.Auxiliary.{u,x,y} hw hg hc he) where
  original : Y.remove.Cells
  induced : ∀ j, (Y.induced j).Cells
  lower : ∀ N hn R hr, (Y.lower N hn R hr).Cells

def cellsPoint (z : ℂ) : (point.{u,x,y} L hw hg hc he z).Cells :=
  ⟨LeviBlock.cellsPoint _ z, fun _ => LeviBlock.cellsPoint _ z,
    fun _ _ _ _ => LeviBlock.cellsPoint _ z⟩

variable {X Y : L.Auxiliary.{u,x,y} hw hg hc he}

def Cells.product (hX : X.Cells) (hY : Y.Cells) : (X.product Y).Cells :=
  ⟨LeviBlock.Cells.product hX.original hY.original (L.C.invariantCut.hasRows _ _),
    fun j => LeviBlock.Cells.product (hX.induced j) (hY.induced j) ((L.Ci j).invariantCut.hasRows _ _),
    fun N hn R hr => LeviBlock.Cells.product (hX.lower N hn R hr) (hY.lower N hn R hr)
      ((L.lowerModel hw hg hc N R hr).C.invariantCut.hasRows _ _)⟩

def Cells.products (hX : X.Cells) (h : L.U.Normalized)
    (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S) :
    ((X.blocks h hi).Cells b) := by
  constructor
  · exact HeightBlock.ChamberCells.product (L.U.localCells (E.image b) (L.character b))
      hX.original X.remove.admissible.sfinite
  · intro N R hr
    simp only [PeelBlocks.family]
    split
    · rename_i hn
      let i : E.Row := ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
      exact HeightBlock.ChamberCells.product
        ((L.Ui i).localCells ((A i).restrict.map b) (fun _ => 1)) (hX.induced i)
        (X.induced i).admissible.sfinite
    · rename_i hn
      let B := L.lowerModel hw hg hc N R hr
      exact HeightBlock.ChamberCells.product
        (B.U.localCells (B.datum.restrict.map b) (fun _ => 1)) (hX.lower N hn R hr)
        (X.lower N hn R hr).admissible.sfinite

end Auxiliary

namespace LocalFactor
variable (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)

def cellsAuxiliary : (W.auxiliary he).Cells := by
  have h := W.represents he
  constructor
  · unfold LeviBlock.Cells
    rw [h.original]
    exact LocalLieFamily.globalCells _ _ _ _ _ _
  · intro j
    unfold LeviBlock.Cells
    rw [h.induced j]
    exact LocalLieFamily.globalCells _ _ _ _ _ _
  · intro N hn R hr
    unfold LeviBlock.Cells
    rw [h.lower N hn R hr]
    exact LocalLieFamily.globalCells _ _ _ _ _ _

def cellsProductList (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) :
    ((W.auxiliary he).productList (Ws.map (fun X => X.auxiliary he))).Cells := by
  induction Ws generalizing W with
  | nil => exact W.cellsAuxiliary he
  | cons X Xs ih => exact (W.cellsAuxiliary he).product (ih X)

def cellsProduct (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) : (product he Ws).Cells := by
  cases Ws with
  | nil => exact Auxiliary.cellsPoint 1
  | cons W Ws => exact W.cellsProductList he Ws

/-- Construct all the cells from the integral local double cosets. -/
def cellsProducts (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc))
    (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) (b : RegularParameter π ρ S) :
    ((product he Ws).blocks h hi).Cells b :=
  (cellsProduct he Ws).products h hi b

end LocalFactor
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
