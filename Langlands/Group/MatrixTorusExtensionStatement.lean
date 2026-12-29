import Langlands.Group.DiagonalTorusRoots
import Langlands.Stabilization.StandardModel.SigmaData
import Langlands.Endoscopy.Weighted.LatticeExponential

/-! # Extending a torus inclusion to complex reductive matrix groups -/

open Langlands.Endoscopy.Parameter Langlands.Stabilization.StandardModel
open Multiplicative Topology

set_option autoImplicit false

namespace Langlands.Group.MatrixTorusExtension

open DiagonalTorusLie

open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)

/-- A connected reductive matrix group with a diagonalized self-centralizing torus. -/
def IsChart {n : ℕ} {Y : Type} [AddCommGroup Y] (H : Subgroup (ComplexGL n))
    (j : Dual Y →* ComplexGL n) : Prop :=
  Algebraic H ∧ IsConnected (H : Set (ComplexGL n)) ∧
  (∀ N : Subgroup H, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) ∧
  Function.Injective j ∧ j.range ≤ H ∧
  (∃ (p : ComplexGL n) (a : Fin n → Y), ∀ z,
    (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (ofAdd (a i)) : ℂ))) ∧
  H ⊓ Subgroup.centralizer (j.range : Set _) = j.range

/-- On the smaller torus, the two conjugations have the same effect. -/
def Compatible {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
    (j : Dual Y →* ComplexGL n) (j₁ : Dual Y₁ →* ComplexGL n₁) (f : Y₁ →ₗ[ℤ] Y)
    (g : ComplexGL n) (g₁ : ComplexGL n₁) : Prop :=
  let k := fun z : Dual Y => j₁ (z.comp f.toAddMonoidHom.toMultiplicative)
  ∀ z, ∃ z', g * j z * g⁻¹ = j z' ∧ g₁ * k z * g₁⁻¹ = k z'

/-- A torus inclusion identifying roots and respecting the target normalizer extends
    to a closed embedding, generating the target with its centre and intertwining
    compatible conjugations up to an inner automorphism of the source. -/
def ExtensionStatement : Prop :=
  ∀ {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
    [Module.Finite ℤ Y] [Module.Free ℤ Y] [Module.Finite ℤ Y₁] [Module.Free ℤ Y₁]
    (H : Subgroup (ComplexGL n)) (H₁ : Subgroup (ComplexGL n₁))
    (j : Dual Y →* ComplexGL n) (j₁ : Dual Y₁ →* ComplexGL n₁),
    IsChart H j → IsChart H₁ j₁ → ∀ f : Y₁ →ₗ[ℤ] Y, Function.Surjective f →
    Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y} →
    (∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) →
    ∃ i : H →* ComplexGL n₁, IsClosedEmbedding i ∧ i.range ≤ H₁ ∧
      (∀ z (hz : j z ∈ H), i ⟨_, hz⟩ = j₁ (z.comp f.toAddMonoidHom.toMultiplicative)) ∧
      (∀ y ∈ H₁, ∃ (c : ↥(H₁ ⊓ Subgroup.centralizer (H₁ : Set _))) (h : H), y = c.val * i h) ∧
      ∀ (g : ComplexGL n) (g₁ : ComplexGL n₁),
        g ∈ Subgroup.normalizer (H : Set _) →
        g ∈ Subgroup.normalizer (j.range : Set _) →
        g₁ ∈ Subgroup.normalizer (H₁ : Set _) →
        g₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
        Compatible j j₁ f g g₁ →
        ∃ t : H, ∀ h h' : H, g * h.val * g⁻¹ = h'.val →
          g₁ * i h * g₁⁻¹ = i (t * h' * t⁻¹)

end Langlands.Group.MatrixTorusExtension
