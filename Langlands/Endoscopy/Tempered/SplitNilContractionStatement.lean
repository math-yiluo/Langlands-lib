import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Contraction modulo the lattice of infinitesimal isometries -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix

/-- Infinitesimal isometries carrying the model lattice into itself. -/
def lieModel (b : Family) (n : ℕ) (F : Type) [Field F] [CharZero F] [ValuativeRel F] :
    AddSubgroup (lieSpace b n F) where
  carrier := {x | ∀ v ∈ modelLattice b n F, x.val *ᵥ v ∈ modelLattice b n F}
  zero_mem' := by
    intro v _
    rw [Submodule.coe_zero, Matrix.zero_mulVec]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    intro v hv
    rw [Submodule.coe_add, Matrix.add_mulVec]
    exact Submodule.add_mem _ (hx v hv) (hy v hv)
  neg_mem' {x} hx := by
    intro v hv
    rw [Submodule.coe_neg, Matrix.neg_mulVec]
    exact Submodule.neg_mem _ (hx v hv)

/-- A single conjugation contracts the nilpotent and carries each
inverse lattice shift into the tangent space modulo the same lattice. -/
def SplitNilContractionStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    ∀ p : Fˣ, (p : F) ∈ (ValuativeRel.valuation F).integer →
    ∀ x ∈ lieModel b n F, IsNilpotent x.val →
      ∃ g : points b n F, p⁻¹ • g • x ∈ lieModel b n F ∧
        ∀ r ∈ lieModel b n F, ∃ u y : lieSpace b n F,
          u - g⁻¹ • r ∈ lieModel b n F ∧ u.val = y.val * x.val - x.val * y.val

end Langlands.Endoscopy.SplitBC
