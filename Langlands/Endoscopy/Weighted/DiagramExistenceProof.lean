import Langlands.Endoscopy.Weighted.DiagramExistenceForward
import Langlands.Endoscopy.Weighted.DiagramMatchingTransportProof
import Langlands.Endoscopy.Weighted.DiagramRemovalProof

/-! # Rational diagrams for regular matching pairs: assembly -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe v

open DiagramExistence in
theorem diagramExistence_of (hT : DiagramMatchingTransportStatement.{v})
    (hR : DiagramRemovalStatement.{0, v}) : DiagramExistenceStatement.{v} := by
  intro F _ _ _ _ _ D hpin hreg Z X A Γ B O gamma hγ hcγ
  have h1 : ∀ δ, Z.Rational ((B.chart O.δ).symm δ) → IsMulCommutative (B.centralizer δ) →
      (O.GeometricPair gamma δ ↔ δ ∈ O.diagramLocus gamma) := by
    intro δ hδ hcδ
    refine ⟨forward hT hpin hreg O gamma δ hγ hδ hcγ hcδ, ?_⟩
    rintro ⟨P, hP⟩
    exact (hR O gamma).1 P δ hP
  refine ⟨h1, ?_⟩
  intro u₀ ε hdec hcomm hcpt hfix huni htor hempty
  have hempty' := ((hR O gamma).2 u₀ ε hdec hcomm hcpt hcγ hfix huni htor).2 hempty
  ext δ
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hδ hcδ hpair
  have hmem := (h1 δ hδ hcδ).mp hpair
  rw [hempty'] at hmem
  exact hmem

/-- On the regular locus the rational points of the geometric matching class
of `gamma` are exactly the points joined to `gamma` by a rational diagram, and
when the torsion factor `ε` of a compact `gamma = u₀ * ε` has an empty diagram
locus, no regular rational point matches `gamma`. -/
theorem diagramExistence : DiagramExistenceStatement.{v} :=
  diagramExistence_of diagramMatchingTransport diagramRemoval.{0, v}

end Langlands.Endoscopy.Weighted
