import Langlands.Endoscopy.Weighted.PlaceClassLabels

/-! # Compact labels and discriminant factors on induced rows -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection InvariantCut
open scoped ValuativeRel Classical
universe u t v' v w a b c x y
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

namespace HeightBlock.ChamberCells
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a : Submodule ℝ V} {R : Finset V} {B : HeightBlock.{w,x,y} a}
  {Z : Type*} [AddCommGroup Z]

/-- Labels with coefficient one. -/
abbrev UnitLabels (A : B.ChamberCells R) (d : ℝ) := A.ClassLabels (0 : AddChar ℤ ℂ) d

/-- A trivial character permits any class invariant. -/
def UnitLabels.withInvariant {A : B.ChamberCells R} {d : ℝ} (D : A.UnitLabels d)
    (i : B.C → Z) : A.ClassLabels (0 : AddChar Z ℂ) d :=
  ⟨D.labels, i, D.eval, D.factor⟩

end HeightBlock.ChamberCells

variable {Γ : Type v} [Group Γ] {D : BasedDatum.{a,b,c}}
  {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {E : RootInduction ρ σ S M}

variable [Finite Γ] {A : InducedDiagram E} {p : ℕ} [Fact p.Prime]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {π : UnramifiedQuotient F Γ} [CharP F p]

namespace RootInduction.LocalData
variable {L : E.LocalData A π e} {hw : ¬ p ∣ Nat.card D.datum.weylGroup} {hg : ¬ p ∣ Nat.card Γ}
  {hd : LeviDirections σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}

open HeightBlock.ChamberCells
namespace Auxiliary.Cells
variable {Y : L.Auxiliary.{u,x,y} hw hg hc he}

/-- Discriminant products indexed by the induced data at the top and in proper Levis. -/
structure NodeLabels (C : Y.Cells) (top : E.Row → ℝ)
    (lower : ∀ N : L.C.invariantCut.Interval, N ≠ ⊤ → ∀ R,
      (L.C.invariantCut.cuts E).Admits N R → ℝ) where
  induced : ∀ j, (C.induced j).UnitLabels (top j)
  proper : ∀ N hn R hr, (C.lower N hn R hr).UnitLabels (lower N hn R hr)

end Auxiliary.Cells

namespace LocalFactor
variable (W : L.LocalFactor.{u,t,v'} hw hg hc) (he : InvariantFrame σ e)

def topFactor (j : E.Row) : ℝ :=
  (W.X.induced j).U.halfDensity (((A j).restrict.along W.f).map W.b)

def lowerFactor (N : L.C.invariantCut.Interval) (hn : N ≠ ⊤) (R : Node S)
    (hr : (L.C.invariantCut.cuts E).Admits N R) : ℝ :=
  (W.X.lower N hn R hr).U.halfDensity
    (((L.lowerModel hw hg hc N R hr).datum.restrict.along W.f).map W.b)

def auxiliaryNodes : (W.cellsAuxiliary he).NodeLabels W.topFactor W.lowerFactor where
  induced j := ClassLabels.transport ((W.represents he).induced j)
    ⟨LocalLieFamily.globalLabels _ _ _ _ _ _ (W.X.induced j).normalized.standard,
      fun _ => 0, fun _ => rfl, rfl⟩
  proper N hn R hr := ClassLabels.transport ((W.represents he).lower N hn R hr)
    ⟨LocalLieFamily.globalLabels _ _ _ _ _ _ (W.X.lower N hn R hr).normalized.standard,
      fun _ => 0, fun _ => rfl, rfl⟩

/-- Multiply the compact spaces over a nonempty list of auxiliary places. -/
def nodeList (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) :
    (W.cellsProductList he Ws).NodeLabels
      (fun j => ((W :: Ws).map fun Y => Y.topFactor j).prod)
      (fun N hn R hr => ((W :: Ws).map fun Y => Y.lowerFactor N hn R hr).prod) := by
  induction Ws generalizing W with
  | nil =>
    constructor
    · intro j
      rw [show ([W].map fun Y => Y.topFactor j).prod = W.topFactor j by simp]
      exact (W.auxiliaryNodes he).induced j
    · intro N hn R hr
      rw [show ([W].map fun Y => Y.lowerFactor N hn R hr).prod = W.lowerFactor N hn R hr by simp]
      exact (W.auxiliaryNodes he).proper N hn R hr
  | cons X Xs ih =>
    let Y := (X.auxiliary he).productList (Xs.map fun Z => Z.auxiliary he)
    exact ⟨fun j => ClassLabels.product ((W.auxiliaryNodes he).induced j) ((ih X).induced j)
      (Y.induced j).admissible.sfinite,
      fun N hn R hr => ClassLabels.product ((W.auxiliaryNodes he).proper N hn R hr)
        ((ih X).proper N hn R hr) (Y.lower N hn R hr).admissible.sfinite⟩

def nodeAuxiliary (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) :
    (cellsProduct he Ws).NodeLabels
      (fun j => (Ws.map fun Y => Y.topFactor j).prod)
      (fun N hn R hr => (Ws.map fun Y => Y.lowerFactor N hn R hr).prod) := by
  cases Ws with
  | nil => exact ⟨fun _ => ClassLabels.point _ _ _, fun _ _ _ _ => ClassLabels.point _ _ _⟩
  | cons W Ws => exact W.nodeList he Ws

variable (Ws : List (L.LocalFactor.{u,t,v'} hw hg hc)) (b : RegularParameter π ρ S)
  (N : L.C.invariantCut.Interval) (R : Node S) (hr : (L.C.invariantCut.cuts E).Admits N R)

def nodeFactor : ℝ :=
  if hn : N = ⊤ then
    let j : E.Row := ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
    (L.Ui j).halfDensity ((A j).restrict.map b) * (Ws.map fun W => W.topFactor j).prod
  else
    let B := L.lowerModel hw hg hc N R hr
    B.U.halfDensity (B.datum.restrict.map b) * (Ws.map fun W => W.lowerFactor N hn R hr).prod

private def moveLabels {R : Node S} {X Y : InducedBlocks.{u,t,t} ρ R e}
    (h : X = Y) {A : Y.WholeCells} {d : ℝ} (D : A.UnitLabels d) :
    UnitLabels (B := X.wholeBlock.block)
      (Eq.mpr (congrArg (fun I => I.WholeCells) h) A) d := by
  subst X
  exact D

/-- The retained family contributes its own compact labels and factor. -/
def nodeProducts (h : L.U.Normalized) (hi : ∀ i, (L.Ui i).Normalized) :
    ((cellsProducts he Ws h hi b).induced N R hr).UnitLabels (nodeFactor Ws b N R hr) := by
  by_cases hn : N = ⊤
  · let j : E.Row := ⟨R, by rw [← (L.C.invariantCut.cuts E).admits_top, ← hn]; exact hr⟩
    simp only [cellsProducts, Auxiliary.Cells.products, PeelBlocks.family, nodeFactor, dite_eq_left hn]
    let T := (product he Ws).blocks h hi
    have hx : (T.family b).row N R hr = T.topRow b j := by
      simp only [PeelBlocks.family, dite_eq_left hn]
      rfl
    exact moveLabels hx (ClassLabels.product (A := (L.Ui j).localCells ((A j).restrict.map b) (fun _ => 1))
      ⟨(L.Ui j).localLabels ((A j).restrict.map b) (fun _ => 1) (hi j).standard,
        fun _ => 0, fun _ => rfl, rfl⟩
      ((nodeAuxiliary he Ws).induced j) ((product he Ws).induced j).admissible.sfinite)
  · let B := L.lowerModel hw hg hc N R hr
    simp only [cellsProducts, Auxiliary.Cells.products, PeelBlocks.family, nodeFactor, dite_eq_right hn]
    let T := (product he Ws).blocks h hi
    have hx : (T.family b).row N R hr = (T.lower N hn R hr).blocks b := by
      simp only [PeelBlocks.family, dite_eq_right hn]
    exact moveLabels hx (ClassLabels.product (A := B.U.localCells (B.datum.restrict.map b) (fun _ => 1))
      ⟨B.U.localLabels (B.datum.restrict.map b) (fun _ => 1) B.normalized.standard,
        fun _ => 0, fun _ => rfl, rfl⟩
      ((nodeAuxiliary he Ws).proper N hn R hr) ((product he Ws).lower N hn R hr).admissible.sfinite)

end LocalFactor
end RootInduction.LocalData
end Langlands.Endoscopy.Weighted
