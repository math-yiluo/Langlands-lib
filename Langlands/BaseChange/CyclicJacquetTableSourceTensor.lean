import Langlands.BaseChange.CyclicJacquetTableTensor
import Langlands.Representation.Induction.HeterogeneousPairs
import Langlands.Representation.Parabolic.RefinedJacquetTensor
import Langlands.Representation.Tensor.FiniteFiltration
import Langlands.Representation.Tensor.FlattenedGLRefinement

/-!
# The source Jacquet tensor in table coordinates

The normalized refined Jacquet module of a source tensor is the flattened
tensor of the block Jacquet factors, using the ranks of the source intersections.
-/

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric FiniteTensor

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
  {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C)

attribute [local irreducible] source target

local notation "S" => source w
local notation "D" => B.flatten (source w)
local notation "idx" => B.flattenBlockEquiv (source w)

/-- The individual source factors indexed by a source block and its inner block. -/
abbrev SourceFactors :=
  letI := T.topology
  ∀ (i : Fin B.length) (j : Fin (S i).length),
    SmoothRep.{0, u, v} ℂ (GeneralLinear ((S i).size j) F.Carrier)

/-- Read the source factors in the order of the flattened source refinement. -/
def flattenedSourceFactor (A : SourceFactors.{u, v} F T w) (k : Fin (D).length) :
    letI := T.topology
    SmoothRep.{0, u, v} ℂ (GeneralLinear ((D).size k) F.Carrier) :=
  A ((idx).symm k).1 ((idx).symm k).2

private theorem sourceFactor_cast (A : SourceFactors.{u, v} F T w)
    (q q' : (i : Fin B.length) × Fin (S i).length) (e : q' = q)
    (h : (S q'.1).size q'.2 = (S q.1).size q.2) :
    letI := T.topology
    (h ▸ A q'.1 q'.2 : SmoothRep.{0, u, v} ℂ
      (GeneralLinear ((S q.1).size q.2) F.Carrier)) = A q.1 q.2 := by
  subst q'
  rfl

private theorem flattenedSourceFactor_cast (A : SourceFactors.{u, v} F T w)
    (i : Fin B.length) (j : Fin (S i).length) :
    letI := T.topology
    (B.flatten_size_flattenBlockEquiv S ⟨i, j⟩ ▸ flattenedSourceFactor F T w A (idx ⟨i, j⟩) :
      SmoothRep.{0, u, v} ℂ (GeneralLinear ((S i).size j) F.Carrier)) = A i j :=
  sourceFactor_cast F T w A ⟨i, j⟩ _ ((idx).symm_apply_apply ⟨i, j⟩) _

/-- The tensor grouped by source blocks, on the actual refined subgroup. -/
def nestedSourceRepresentation (A : SourceFactors.{u, v} F T w) :
    letI := T.topology
    Representation ℂ (refinedLevi F.Carrier B S)
      (PiTensorProduct ℂ (fun i : Fin B.length =>
        PiTensorProduct ℂ (fun j : Fin (S i).length => A i j))) := by
  letI := T.topology
  let blockAction (i : Fin B.length) :
      Representation ℂ ((S i).Levi F.Carrier)
        (PiTensorProduct ℂ (fun j : Fin (S i).length => A i j)) :=
    (S i).blockTensor (fun j => (A i j).representation)
  exact (FiniteTensor.external blockAction).comp
    (refinedLeviEquiv F.Carrier B S).symm.toMonoidHom

private def castSourceFactors (A : SourceFactors.{u, v} F T w) :
    SourceFactors.{u, v} F T w := fun i j =>
  B.flatten_size_flattenBlockEquiv S ⟨i, j⟩ ▸ flattenedSourceFactor F T w A (idx ⟨i, j⟩)

private theorem castSourceFactors_eq (A : SourceFactors.{u, v} F T w) :
    castSourceFactors F T w A = A :=
  funext fun i => funext (flattenedSourceFactor_cast F T w A i)

set_option maxHeartbeats 1500000 in
private def sourceTableRegroupCastEquiv (A : SourceFactors.{u, v} F T w) :
    (sourceTableRepresentation w F T (flattenedSourceFactor F T w A)).Equiv
      (nestedSourceRepresentation F T w (castSourceFactors F T w A)) := by
  letI := T.topology
  have h : sourceTableRepresentation w F T (flattenedSourceFactor F T w A) =
      (FiniteTensor.external (fun k => (flattenedSourceFactor F T w A k).representation)).comp
        ((D).leviRefinementEquiv B S idx
          (fun q => (B.flatten_size_flattenBlockEquiv S q).symm) F.Carrier).symm.toMonoidHom := by
    rw [leviRefinementEquiv_flatten]
    rfl
  refine (equivOfRepresentationEq h).trans ?_
  unfold nestedSourceRepresentation castSourceFactors
  exact glRefinementEquiv F T D B S idx
    (fun q => (B.flatten_size_flattenBlockEquiv S q).symm) (flattenedSourceFactor F T w A)

/-- The rank-aware regrouping at the source refinement. -/
def sourceTableRegroupEquiv (A : SourceFactors.{u, v} F T w) :
    (sourceTableRepresentation w F T (flattenedSourceFactor F T w A)).Equiv
      (nestedSourceRepresentation F T w A) :=
  Eq.rec (motive := fun factors _ =>
    (sourceTableRepresentation w F T (flattenedSourceFactor F T w A)).Equiv
      (nestedSourceRepresentation F T w factors))
    (sourceTableRegroupCastEquiv F T w A) (castSourceFactors_eq F T w A)

set_option maxHeartbeats 1500000 in
/-- Factor the upper normalized Jacquet module and flatten the resulting source tensor. -/
def sourceTableJacquetEquiv
    (X : ∀ i : Fin B.length, Rep.{v} ℂ (GeneralLinear (B.size i) F.Carrier))
    (A : SourceFactors.{u, v} F T w)
    (e : letI := T.topology
      ∀ i, (T.normalizedJacquet (S i) (X i).ρ).Equiv
        ((S i).blockTensor (fun j => (A i j).representation))) :
    (T.normalizedRefinedJacquet B S (B.blockTensor (fun i => (X i).ρ))).Equiv
      (sourceTableRepresentation w F T (flattenedSourceFactor F T w A)) := by
  letI := T.topology
  refine (RefinedJacquetTensor.jacquetEquiv T B S X).trans ?_
  refine Representation.Equiv.trans ?_ (sourceTableRegroupEquiv F T w A).symm
  unfold nestedSourceRepresentation
  exact (FiniteTensor.congrEquiv (fun i => (e i).precomp
    (Pi.evalMonoidHom (fun j => (S j).Levi F.Carrier) i))).precomp
      (refinedLeviEquiv F.Carrier B S).symm.toMonoidHom

/-- A source tensor whose block Jacquet modules split into external tensors
has the flattened source factors as its actual refined Jacquet module. -/
def CyclicJacquetTableSourceTensorStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    {n : ℕ} {B C : BlockShape n} (w : MinimalRepresentatives B C),
    letI := T.topology
    ∀ (X : ∀ i : Fin B.length, Rep.{v} ℂ (GeneralLinear (B.size i) F.Carrier))
      (A : SourceFactors.{u, v} F T w),
      (∀ i, Nonempty ((T.normalizedJacquet (source w i) (X i).ρ).Equiv
        ((source w i).blockTensor (fun j => (A i j).representation)))) →
      Nonempty ((T.normalizedRefinedJacquet B (source w) (B.blockTensor (fun i => (X i).ρ))).Equiv
        (sourceTableRepresentation w F T (flattenedSourceFactor F T w A)))

theorem cyclicJacquetTableSourceTensor : CyclicJacquetTableSourceTensorStatement.{u, v} := by
  intro p hp F T n B C w X A h
  exact ⟨sourceTableJacquetEquiv F T w X A (fun i => (h i).some)⟩

end Langlands.BaseChange.CyclicJacquetTableRefinement
