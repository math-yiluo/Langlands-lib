import Langlands.Endoscopy.Data.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! # A bound on the outer automorphisms of a matrix endoscopic datum -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- Structural properties of a maximal torus of a connected reductive matrix group.
Its translates by normalizers are conjugate under the group. A normalizer acting
trivially on this torus acts on the group by an inner automorphism. -/
def HasDiagonalCartan {n : ℕ} (H : Subgroup (ComplexGL n)) : Prop :=
  ∃ T : Subgroup (ComplexGL n), T ≤ H ∧
    (∃ b : ComplexGL n, ∀ t ∈ T, (b * t * b⁻¹).val.IsDiag) ∧
    (∀ x ∈ Subgroup.normalizer (H : Set _), ∃ h ∈ H, h * x ∈ Subgroup.normalizer (T : Set _)) ∧
    (∀ x ∈ Subgroup.normalizer (H : Set _), x ∈ Subgroup.centralizer (T : Set _) →
      ∃ h ∈ H, ∀ y ∈ H, x * y * x⁻¹ = h * y * h⁻¹)

/-- The representation degree bounds the number of different induced outer automorphisms. -/
def OuterFiniteStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a),
    HasDiagonalCartan D.dual → Finite D.Out ∧ Nat.card D.Out ≤ L.n ^ L.n

end Langlands.Stabilization.Coefficient
