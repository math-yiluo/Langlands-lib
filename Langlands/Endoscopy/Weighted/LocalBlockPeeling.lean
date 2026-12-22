import Langlands.Endoscopy.Weighted.InducedBlocks
import Langlands.Endoscopy.Weighted.InducedPeeling

/-! # Peeling measured products with a specified local Lie family -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction
open _root_.AlgebraicGeometry GroupScheme Nonstandard CentralProjection Classical

universe u x y a b c v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]
  {D : BasedDatum.{a,b,c}} {π : UnramifiedQuotient F Γ} {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {E : RootInduction ρ σ S M} {A : InducedDiagram E}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {R : Node S} {Place : Type*}

/-- Local model and auxiliary block for a subsystem inside a proper original Levi. -/
structure LowerRow (π : UnramifiedQuotient F Γ) (h : InvariantCut σ M) (hc : E.HasChamber)
    (he : InvariantFrame σ e) (hr : R.val ∩ M = S) where
  datum : InducedDatum ρ R
  C : LocalLevi π datum.η datum.T
  U : LocalLieFamily C (datum.frame e)
  pinning : C.Integral
  remove : LeviBlock.{w,x,y} (C.invariantCut.fixedRow (datum.directions h hc hr)
    (datum.invariant (he.twist E)) ⊤)

def LowerRow.blocks {h : InvariantCut σ M} {hc : E.HasChamber} {he : InvariantFrame σ e}
    {hr : R.val ∩ M = S} (T : LowerRow.{u,x,y} π h hc he hr) (b : RegularParameter π ρ S) :
    InducedBlocks.{u,x,y} ρ R e where
  datum := T.datum
  directions := T.datum.directions h hc hr
  invariant := T.datum.invariant (he.twist E)
  keep := T.U.leviBlock T.pinning (T.datum.directions h hc hr) (T.datum.invariant (he.twist E))
    (T.datum.restrict.map b) (fun _ => 1)
  remove := T.remove

namespace LocalData

/-- Supply the removed blocks for the original and reachable local families,
and both sides of each additional row inside a proper Levi. -/
structure PeelBlocks (L : E.LocalData A π e) (hd : LeviDirections σ M) (hc : E.HasChamber)
    (he : InvariantFrame σ e) where
  pinning : L.C.Integral
  inducedPinning : ∀ i, (L.Ci i).Integral
  remove : LeviBlock.{w,x,y} (hd.cut.fixedRow hd he ⊤)
  inducedRemove : ∀ i, LeviBlock.{w,x,y} ((L.Ci i).invariantCut.fixedRow
    (E.directions A hd hc i) (he.induced E A i) ⊤)
  lower : ∀ N : hd.cut.Interval, N ≠ ⊤ → ∀ R, ∀ hr : (hd.cut.cuts E).Admits N R,
    LowerRow.{u,x,y} π hd.cut hc he ((hd.cut.cuts E).inter hr)

namespace PeelBlocks
variable {L : E.LocalData A π e} {hd : LeviDirections σ M} {hc : E.HasChamber}
  {he : InvariantFrame σ e} (T : PeelBlocks.{u,x,y} L hd hc he)
  (b : RegularParameter π ρ S) (P : PlacePartition Place)

/-- Keep the original Lie integral with the given class character. -/
def original : Set Place → hd.cut.Interval → ℂ :=
  hd.cut.blockValues hd he P (L.U.leviBlock T.pinning hd he (E.image b) (L.character b)) T.remove

/-- Top rows use exactly the induced families of the local equation. -/
def topRow (i : E.Row) : InducedBlocks.{u,x,y} ρ i.val e where
  datum := A i
  directions := E.directions A hd hc i
  invariant := he.induced E A i
  keep := (L.Ui i).leviBlock (T.inducedPinning i) (E.directions A hd hc i) (he.induced E A i)
    ((A i).restrict.map b) (fun _ => 1)
  remove := T.inducedRemove i

/-- Fill the stable recursion in each Levi, including those below the ambient group. -/
def family : InducedBlockFamily.{u,x,y} hd.cut E e where
  row N R hr := if hN : N = ⊤ then
      T.topRow b ⟨R, by rw [← (hd.cut.cuts E).admits_top, ← hN]; exact hr⟩
    else (T.lower N hN R hr).blocks b

theorem family_top (i : E.Row) :
    (T.family b).values P P.keep i.val =
      (L.Ui i).family.value ((A i).restrict.map b) (fun _ => 1) := by
  have hr : (hd.cut.cuts E).Admits ⊤ i.val := by
    rw [(hd.cut.cuts E).admits_top]
    exact i.property
  have hrow : (T.family b).row ⊤ i.val hr = T.topRow b i := by
    simp only [family]
    rw [dite_eq_left True.intro]
  rw [InducedBlockFamily.values_at _ he P hr, hrow, InducedBlocks.value_keep]
  exact (L.Ui i).leviBlock_value_top (T.inducedPinning i) (E.directions A hd hc i)
    (he.induced E A i) ((A i).restrict.map b) (fun _ => 1)

/-- The endoscopic expansion on the measured blocks at one set of places. -/
def expansion : Set Place → hd.cut.Interval → ℂ :=
  (hd.cut.centers hd hc he).coset.endoscopic ((T.family b).values P)

/-- Cancel the auxiliary places. The two comparison identities concern the whole
product and the removed places. The retained values are identified by construction. -/
theorem equation (hcomp : (T.family b).Compatible he)
    (hw : ∀ N, T.original b P P.whole N = T.expansion b P P.whole N)
    (hr : ∀ N, T.original b P P.remove N = T.expansion b P P.remove N)
    (hn : T.remove.value ⊥ ≠ 0) : L.Equation b := by
  let H := hd.cut.centers hd hc he
  refine L.equation_of_peeling b H P (T.original b P) ((T.family b).values P)
    (hd.cut.block_splits hd he P _ T.remove) ((T.family b).ordinary he P H hcomp)
    hw hr ?_ ?_ (T.family_top b P)
  · simpa only [original, InvariantCut.blockValues, PlacePartition.assemble_remove] using hn
  · simp only [original, InvariantCut.blockValues, PlacePartition.assemble_keep]
    exact L.U.leviBlock_value_top T.pinning hd he (E.image b) (L.character b)

end PeelBlocks
end LocalData
end Langlands.Endoscopy.Weighted.RootInduction
