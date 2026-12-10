import Langlands.BaseChange.CyclicJacquetSteinbergTwist
import Langlands.BaseChange.CyclicJacquetTablePiece
import Langlands.BaseChange.CyclicPrincipalSeriesRowFactorization

/-!
# Jacquet table pieces of the cyclic Steinberg induction

A cell carries its source row's unramified phase and the real exponent of
the normalized Steinberg cut.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor Unramified CyclicPrincipalSeriesRowFactorization
open Langlands.Parabolic
open scoped BigOperators

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup
attribute [local irreducible] source target

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

/-- The centered Steinberg row with its unramified phase. -/
def steinbergSourceRow (i : Fin (rowShape h).length) :
    SmoothRep.{0, u, max u v} ℂ (GeneralLinear ((rowShape h).size i) F.Carrier) :=
  (CyclicCenteredSteinberg.steinberg.{u, v} F d).twist
    ((T).determinantUnramifiedCharacter (d + 1) (ζ ^ i.val))
    ((T).isOpen_ker_determinantUnramifiedCharacter (d + 1) (ζ ^ i.val))

variable {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C)

/-- The cut exponent at this position of the source row. -/
def steinbergCellExponent (i : Fin (rowShape h).length) (j : Fin (source w i).length) : ℝ :=
  cyclicSteinbergCutExponent (d + 1) (∑ k with k < j, (source w i).size k)
    ((source w i).size j)

/-- The source cell, twisted by both its cut exponent and its row phase. -/
def steinbergSourceCells : SourceFactors.{u, max u v} F T w := fun i j =>
  let k := (source w i).size j
  let s := steinbergCellExponent h w i j
  let A := cyclicSteinbergAtRank.{u, v} F k ((source w i).positive j)
  (A.twist ((T).determinantPowerCharacter k s) ((T).isOpen_ker_determinantPowerCharacter k s)).twist
    ((T).determinantUnramifiedCharacter k (ζ ^ i.val))
    ((T).isOpen_ker_determinantUnramifiedCharacter k (ζ ^ i.val))

set_option maxHeartbeats 1500000 in
/-- The blockwise normalized Jacquet comparison supplied by the Steinberg cut formula. -/
def steinbergSourceRowJacquetEquiv (i : Fin (rowShape h).length) :
    ((T).normalizedJacquet (source w i) (steinbergSourceRow.{u, v} F h ζ i).representation).Equiv
      ((source w i).blockTensor (fun j => (steinbergSourceCells.{u, v} F h ζ w i j).representation)) :=
  (cyclicJacquetSteinbergTwist.{u, v} p F d (source w i)
    ((T).unramifiedCharacter (ζ ^ i.val))).some

/-- The transported source cells, induced separately in each target block. -/
def steinbergTableRepresentation :=
  RefinedInductionTensor.externalRepresentation F T C (target w)
    (targetTableFactors F T w (steinbergSourceCells.{u, v} F h ζ w))

set_option maxHeartbeats 6000000 in
/-- The actual geometric piece of the cyclic Steinberg induction at a table. -/
def steinbergGeometricPieceEquiv
    (hS : sourceLevi F.Carrier (rowShape h) C w.1 = refinedLevi F.Carrier (rowShape h) (source w))
    (hR : sourceLevi F.Carrier C (rowShape h) w.1⁻¹ = refinedLevi F.Carrier C (target w)) :
    ((geometricPieceFunctor T (rowShape h) C w.1 (source w) (target w) hS hR).obj
      (externalSmoothObject (steinbergSourceRow.{u, v} F h ζ))).ρ.Equiv
      (steinbergTableRepresentation.{u, v} F h ζ w) :=
  tableGeometricPieceEquiv F T w hS hR (steinbergSourceRow F h ζ)
    (steinbergSourceCells F h ζ w) (steinbergSourceRowJacquetEquiv F h ζ w)

/-- Every piece of the cyclic Steinberg Jacquet calculation uses normalized
induction of its transported, phase-twisted Steinberg cuts. -/
def CyclicJacquetSteinbergPieceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) {m r d : ℕ}
    (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
    {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C),
    let hI := cyclicJacquetTableRefinement F.Carrier w
    Nonempty (((geometricPieceFunctor T (rowShape h) C w.1 (source w) (target w)
      hI.1.2.1 hI.2.2.1).obj (externalSmoothObject (steinbergSourceRow.{u, v} F h ζ))).ρ.Equiv
      (steinbergTableRepresentation.{u, v} F h ζ w))

theorem cyclicJacquetSteinbergPiece : CyclicJacquetSteinbergPieceStatement.{u, v} := by
  intro p hp F m r d h ζ C w
  let hI := cyclicJacquetTableRefinement F.Carrier w
  exact ⟨steinbergGeometricPieceEquiv F h ζ w hI.1.2.1 hI.2.2.1⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
