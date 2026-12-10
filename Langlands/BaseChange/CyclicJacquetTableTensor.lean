import Langlands.BaseChange.CyclicJacquetTableTransport
import Langlands.Representation.Geometric.ParabolicOrbitNormalizedCoefficient
import Langlands.Representation.Tensor.GLRefinement

/-!
# Table transport of a tensor of block representations

Inverse intersection conjugation carries the external tensor of the flattened source
factors to the tensor regrouped by target blocks.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor

universe u v

variable {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)

local notation "D" => B.flatten (source w)
local notation "E" => C.flatten (target w)

/-- Number the inner factors of each target block by their flattened source indices. -/
def targetGrouping :
    ((i : Fin C.length) × Fin (target w i).length) ≃ Fin (D).length :=
  (C.flattenBlockEquiv (target w)).trans (cellBlockEquiv w).symm

theorem targetGrouping_size (q : (i : Fin C.length) × Fin (target w i).length) :
    (target w q.1).size q.2 = (D).size (targetGrouping w q) := by
  have h := cellBlockEquiv_size w (targetGrouping w q)
  change (D).size (targetGrouping w q) =
    (E).size ((cellBlockEquiv w) ((cellBlockEquiv w).symm (C.flattenBlockEquiv (target w) q))) at h
  rw [Equiv.apply_symm_apply, C.flatten_size_flattenBlockEquiv] at h
  exact h.symm

section Group

variable (F : Type u) [Field F]
  (hS : sourceLevi F B C w.1 = refinedLevi F B (source w))
  (hR : sourceLevi F C B w.1⁻¹ = refinedLevi F C (target w))

theorem inverseConjugation_targetGrouping (m : refinedLevi F C (target w)) :
    (flattenedIntersectionConjugation F B C w.1 (source w) (target w) hS hR).symm
        ((flattenedLeviEquiv F C (target w)).symm m) =
      ((D).leviRefinementEquiv C (target w) (targetGrouping w) (targetGrouping_size w) F).symm m := by
  funext k
  obtain ⟨q, rfl⟩ := (targetGrouping w).surjective k
  rw [cyclicJacquetTableTransport w F hS hR]
  change _ = ((D).nestedLeviEquiv C (target w) (targetGrouping w)
    (targetGrouping_size w) F).symm ((refinedLeviEquiv F C (target w)).symm m)
    (targetGrouping w q)
  rw [(D).nestedLeviEquiv_symm_apply _ _ _ _ _ _ q.1 q.2]
  have readTarget (l : Fin (E).length) (hl : l = C.flattenBlockEquiv (target w) q)
      (hsize : (D).size (targetGrouping w q) = (E).size l) :
      (reindex (finCongr hsize)).symm ((flattenedLeviEquiv F C (target w)).symm m l) =
        reindex (finCongr (targetGrouping_size w q))
          ((refinedLeviEquiv F C (target w)).symm m q.1 q.2) := by
    subst l
    rw [flattenedLeviEquiv_symm_component]
    apply Units.ext
    ext a b
    rfl
  exact readTarget _ ((cellBlockEquiv w).apply_symm_apply _) _

private theorem inverseConjugation_comp_targetGrouping (m : refinedLevi F C (target w)) :
    (flattenedLeviEquiv F B (source w)).symm
        (MulEquiv.subgroupCongr hS
          ((intersectionLeviConjugation F B C w.1).symm
            (MulEquiv.subgroupCongr hR.symm m))) =
      ((D).leviRefinementEquiv C (target w) (targetGrouping w) (targetGrouping_size w) F).symm m := by
  have h := inverseConjugation_targetGrouping w F hS hR m
  simp only [flattenedIntersectionConjugation, MulEquiv.symm_trans_apply,
    MulEquiv.symm_symm, MulEquiv.apply_symm_apply] at h
  exact h

end Group

section Tensor

attribute [local irreducible] source target

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  (hS : sourceLevi F.Carrier B C w.1 = refinedLevi F.Carrier B (source w))
  (hR : sourceLevi F.Carrier C B w.1⁻¹ = refinedLevi F.Carrier C (target w))

/-- The source factor corresponding to a target block and inner index, transported to
that factor's rank. -/
def targetCellFactor (M : letI := T.topology
      ∀ k : Fin (D).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier))
    (i : Fin C.length) (j : Fin (target w i).length) :
    letI := T.topology
    SmoothRep.{0, u, v} ℂ (GeneralLinear ((target w i).size j) F.Carrier) := by
  letI := T.topology
  exact (targetGrouping_size w ⟨i, j⟩).symm ▸ M (targetGrouping w ⟨i, j⟩)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The nested tensor of a family of refined block actions. -/
private def targetRowTensor
    (τ : letI := T.topology
      ∀ (i : Fin C.length) (j : Fin (target w i).length),
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((target w i).size j) F.Carrier)) :
    letI := T.topology
    Representation ℂ (refinedLevi F.Carrier C (target w))
      (PiTensorProduct ℂ (fun i : Fin C.length =>
        PiTensorProduct ℂ (fun j : Fin (target w i).length => τ i j))) := by
  letI := T.topology
  let rowAction (i : Fin C.length) :
      Representation ℂ (∀ j : Fin (target w i).length,
        GeneralLinear ((target w i).size j) F.Carrier)
        (PiTensorProduct ℂ (fun j : Fin (target w i).length => τ i j)) :=
    FiniteTensor.external (fun j => (τ i j).representation)
  exact (FiniteTensor.external rowAction).comp
    (refinedLeviEquiv F.Carrier C (target w)).symm.toMonoidHom

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The nested tensor of the row factors, acting on the actual refined subgroup. -/
def targetTableRepresentation (A : letI := T.topology
      ∀ k : Fin (D).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier)) :=
  let τ : letI := T.topology
      ∀ (i : Fin C.length) (j : Fin (target w i).length),
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((target w i).size j) F.Carrier) :=
    targetCellFactor w F T A
  targetRowTensor w F T τ

/-- The external tensor on the actual refined source Levi, in flattened coordinates. -/
def sourceTableRepresentation (A : letI := T.topology
      ∀ k : Fin (D).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier)) :
    letI := T.topology
    Representation ℂ (refinedLevi F.Carrier B (source w))
      (PiTensorProduct ℂ (fun k : Fin (D).length => A k)) := by
  letI := T.topology
  exact (FiniteTensor.external (fun k => (A k).representation)).comp
    (flattenedLeviEquiv F.Carrier B (source w)).symm.toMonoidHom

private theorem transportedSourceTableRepresentation_eq (A : letI := T.topology
      ∀ k : Fin (D).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier)) :
    letI := T.topology
    refinedIntersectionTransport F.Carrier B C w.1 (source w) (target w) hS hR
        (sourceTableRepresentation w F T A) =
      (FiniteTensor.external (fun k => (A k).representation)).comp
        ((D).leviRefinementEquiv C (target w) (targetGrouping w)
          (targetGrouping_size w) F.Carrier).symm.toMonoidHom := by
  let := T.topology
  apply MonoidHom.ext
  intro m
  simp only [refinedIntersectionTransport, intersectionTransport, sourceTableRepresentation,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  exact congrArg (FiniteTensor.external (fun k => (A k).representation))
    (inverseConjugation_comp_targetGrouping w F.Carrier hS hR m)

set_option maxHeartbeats 1500000 in
/-- Table transport of the actual source tensor is the row-grouped tensor on the actual
target refined Levi. -/
def tableTensorTransportEquiv (A : letI := T.topology
      ∀ k : Fin (D).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier)) :
    letI := T.topology
    (refinedIntersectionTransport F.Carrier B C w.1 (source w) (target w) hS hR
      (sourceTableRepresentation w F T A)).Equiv
      (targetTableRepresentation w F T A) := by
  letI := T.topology
  refine (equivOfRepresentationEq (transportedSourceTableRepresentation_eq w F T hS hR A)).trans ?_
  unfold targetTableRepresentation targetRowTensor targetCellFactor
  exact glRefinementEquiv F T D C (target w) (targetGrouping w) (targetGrouping_size w) A

end Tensor

/-- In both independent universes the actual inverse intersection transport of every
flattened block tensor is the tensor grouped by target rows. -/
def CyclicJacquetTableTensorStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C),
    letI := T.topology
    ∀ (hS : sourceLevi F.Carrier B C w.1 = refinedLevi F.Carrier B (source w))
      (hR : sourceLevi F.Carrier C B w.1⁻¹ = refinedLevi F.Carrier C (target w))
      (A : ∀ k : Fin (B.flatten (source w)).length,
        SmoothRep.{0, u, v} ℂ (GeneralLinear ((B.flatten (source w)).size k) F.Carrier)),
      Nonempty ((refinedIntersectionTransport F.Carrier B C w.1 (source w) (target w) hS hR
        (sourceTableRepresentation w F T A)).Equiv
        (targetTableRepresentation w F T A))

theorem cyclicJacquetTableTensor : CyclicJacquetTableTensorStatement.{u, v} := by
  intro p hp F T n B C w hS hR A
  exact ⟨tableTensorTransportEquiv w F T hS hR A⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
