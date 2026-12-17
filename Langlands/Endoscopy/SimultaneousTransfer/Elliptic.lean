import Langlands.Endoscopy.SimultaneousTransfer

/-! # Elliptic inversion and local comparison for cuspidal transfer -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z

namespace Diagram

variable (D : Diagram.{u,v,w}) (m : D.Rows)

/-- Strongly ambient-regular coordinates over all top data. -/
abbrev Regular := Σ e, (m e).regular

def regularEval (j : D.Regular m) (y : D.Elliptic) : ℂ :=
  (D.stable (D.top j.1)).eval j.2.val (y j.1)

def regularRow (j : D.Regular m) : D.source.Test →ₗ[ℂ] ℂ := (m j.1).row j.2

/-- Detect cuspidal tests using a subset of source orbits and reconstruct those
orbital integrals by the inverse finite matrices of MW I.4.9. -/
structure EllipticInversion : Prop where
  exists_detecting : ∃ S : Set D.source.Index,
    (∀ f, D.source.classOf f ∈ D.cuspidal →
      (∀ i ∈ S, D.source.orbital i f = 0) → D.source.classOf f = 0) ∧
    ∀ i ∈ S, ∃ c : D.Regular m →₀ ℂ,
      ∀ f, D.source.orbital i f = c.sum (fun j a => a * D.regularRow m j f)

variable {Ω : Type z} [TopologicalSpace Ω]

/-- A compact open set of semisimple classes selects those regular points
whose corresponding class belongs to it. `none` is never selected. -/
def over (π : D.Regular m → Option Ω) (U : Set Ω) (j : D.Regular m) : Prop :=
  ∃ η ∈ U, π j = some η

/-- Inputs to the partition of unity in MW I.4.12. The local solution may
vary with the centre, and no matching equations outside its patch are imposed. -/
structure LocalComparison (π : D.Regular m → Option Ω) : Prop where
  support : ∀ y ∈ D.cuspidalTarget, ∃ K : Set Ω, IsCompact K ∧
    ∀ j, D.regularEval m j y ≠ 0 → D.over m π K j
  germs : ∀ y ∈ D.cuspidalTarget, ∀ η : Ω, ∃ U : Set Ω, η ∈ U ∧ IsOpen U ∧ IsCompact U ∧
    ∃ f, D.source.classOf f ∈ D.cuspidal ∧
      ∀ j, D.over m π U j → D.regularRow m j f = D.regularEval m j y
  cutoff : ∀ f, D.source.classOf f ∈ D.cuspidal →
    ∀ U : Set Ω, IsOpen U → IsCompact U → ∃ g, D.source.classOf g ∈ D.cuspidal ∧
      ∀ j, (D.over m π U j → D.regularRow m j g = D.regularRow m j f) ∧
          (¬ D.over m π U j → D.regularRow m j g = 0)

end Diagram

/-- The injectivity step on the lowest filtration piece. -/
def EllipticDetectionStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (m : D.Rows), D.EllipticInversion m →
    ∀ T, D.Transfers m T → ∀ x ∈ D.cuspidal, T x = 0 → x = 0

/-- Glue the local orbital equations, then pass to stable classes by determination. -/
def CuspidalGluingStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (m : D.Rows) {Ω : Type z} [TopologicalSpace Ω]
    (π : D.Regular m → Option Ω), D.LocalComparison m π → (∀ e, (m e).Determines) →
    ∀ T, D.Transfers m T → D.cuspidalTarget ≤ D.cuspidal.map T

end Langlands.Endoscopy.SimultaneousTransfer
