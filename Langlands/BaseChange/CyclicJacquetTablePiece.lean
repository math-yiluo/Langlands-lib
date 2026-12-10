import Langlands.BaseChange.CyclicJacquetTableSourceTensor
import Langlands.Representation.Geometric.GeometricCoarseCentralReflection
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Parabolic.RefinedInductionTensorProof

/-!
# Jacquet table pieces as products of normalized inductions

The source Jacquet factors in each column of the intersection table supply
the coefficient of a normalized induction in that target block.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor
open Langlands.Parabolic

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)

attribute [local irreducible] source target

local notation "S" => source w
local notation "R" => target w

/-- In each target block, take the external tensor of the source factors
transported to its refined Levi. -/
def targetTableFactors (A : SourceFactors.{u, v} F T w) :
    RefinedInductionTensor.Factors.{u, v} F T C R :=
  letI := T.topology
  fun i => externalSmoothObject (fun j => targetCellFactor w F T (flattenedSourceFactor F T w A) i j)

section Piece

set_option maxHeartbeats 6000000 in
/-- Inverse intersection transport groups the source Jacquet factors into the
tensor that supplies the target induction. -/
private def tablePieceCoefficientEquiv :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (hS : sourceLevi F.Carrier B C w.1 = refinedLevi F.Carrier B S)
      (hR : sourceLevi F.Carrier C B w.1⁻¹ = refinedLevi F.Carrier C R)
      (X : ∀ i : Fin B.length, SmoothRep.{0, u, v} ℂ (GeneralLinear (B.size i) F.Carrier))
      (A : SourceFactors.{u, v} F T w),
    (∀ i, (T.normalizedJacquet (S i) (X i).representation).Equiv
      ((S i).blockTensor (fun j => (A i j).representation))) →
    letI J := (T.normalizedRefinedJacquetFunctor B S).obj (externalSmoothObject X)
    letI J' := (subgroupEqualityFunctor _ _ hS.symm).obj J
    letI Q := (intersectionTransportFunctor F.Carrier B C w.1).obj J'
    letI Q' := (subgroupEqualityFunctor _ _ hR).obj Q
    Q'.representation.Equiv
      (RefinedInductionTensor.inducingRepresentation F T C R (targetTableFactors F T w A)) := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  intro hS hR X A e
  let φ := inverseRefinedIntersectionHom F.Carrier B C w.1 S R hS hR
  letI eJac := (sourceTableJacquetEquiv F T w (fun i => (X i).obj) A e).precomp φ
  letI eTransport := tableTensorTransportEquiv w F T hS hR (flattenedSourceFactor F T w A)
  letI eCoeff := geometricPieceCoefficientEquiv T B C w.1 S R hS hR (externalSmoothObject X)
  exact eCoeff.trans (eJac.trans eTransport)

set_option maxHeartbeats 6000000 in
/-- The geometric-lemma piece for a table is the external tensor of the
normalized inductions from its target blocks. -/
def tableGeometricPieceEquiv :
    letI := T.topology
    ∀ (hS : sourceLevi F.Carrier B C w.1 = refinedLevi F.Carrier B (source w))
      (hR : sourceLevi F.Carrier C B w.1⁻¹ = refinedLevi F.Carrier C (target w))
      (X : ∀ i : Fin B.length, SmoothRep.{0, u, v} ℂ (GeneralLinear (B.size i) F.Carrier))
      (A : SourceFactors.{u, v} F T w),
    (∀ i, (T.normalizedJacquet (S i) (X i).representation).Equiv
      ((S i).blockTensor (fun j => (A i j).representation))) →
    ((geometricPieceFunctor T B C w.1 (source w) (target w) hS hR).obj
      (externalSmoothObject X)).ρ.Equiv
      (RefinedInductionTensor.externalRepresentation F T C R (targetTableFactors F T w A)) := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  letI := T.leviTopologicalGroup C
  intro hS hR X A e
  letI eInd := Induction.smoothInducedEquiv (refinedParabolic F.Carrier C R)
    (Langlands.twistEquiv (T.refinedParabolicHalfModulus C R)
      ((tablePieceCoefficientEquiv F T w hS hR X A e).precomp (refinedLeviProjection F.Carrier C R)))
  exact eInd.trans (refinedInductionTensor p F T n C R (targetTableFactors F T w A)).some.val

end Piece

/-- Given the normalized Jacquet tensor in each source block, each actual
geometric-lemma piece is an external tensor of normalized induced actions. -/
def CyclicJacquetTablePieceStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C),
    letI := T.topology
    ∀ (hS : sourceLevi F.Carrier B C w.1 = refinedLevi F.Carrier B (source w))
      (hR : sourceLevi F.Carrier C B w.1⁻¹ = refinedLevi F.Carrier C (target w))
      (X : ∀ i : Fin B.length, SmoothRep.{0, u, v} ℂ (GeneralLinear (B.size i) F.Carrier))
      (A : SourceFactors.{u, v} F T w),
      (∀ i, Nonempty ((T.normalizedJacquet (source w i) (X i).representation).Equiv
        ((source w i).blockTensor (fun j => (A i j).representation)))) →
      Nonempty (((geometricPieceFunctor T B C w.1 (source w) (target w) hS hR).obj
        (externalSmoothObject X)).ρ.Equiv
          (RefinedInductionTensor.externalRepresentation F T C (target w)
            (targetTableFactors F T w A)))

theorem cyclicJacquetTablePiece : CyclicJacquetTablePieceStatement.{u, v} := by
  intro p hp F T n B C w hS hR X A h
  exact ⟨tableGeometricPieceEquiv F T w hS hR X A (fun i => (h i).some)⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
