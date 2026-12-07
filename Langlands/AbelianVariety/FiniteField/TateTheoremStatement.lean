import Langlands.AbelianVariety.FiniteField.Hom
import WeilConjectures.AlgebraicGeometry.AbelianVariety.TateModule

/-! # Tate's homomorphism theorem away from the characteristic -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsAbelianVariety
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianVariety

variable {k : Type u} [Field k]

/-- The `ℤ_ℓ`-module of maps intertwining the Galois actions on `T_ℓ A` and `T_ℓ B`. -/
def tateModuleHomGal (ℓ : ℕ) [Fact ℓ.Prime] (A B : Over (Spec (.of k)))
    [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B] :
    Submodule ℤ_[ℓ] (tateModule ℓ A →ₗ[ℤ_[ℓ]] tateModule ℓ B) where
  carrier := { f | ∀ (σ : Gal(AlgebraicClosure k/k)) x,
    f (galoisRepresentation ℓ A σ x) = galoisRepresentation ℓ B σ (f x) }
  zero_mem' := by
    intro σ x
    simp
  add_mem' := by
    intro f g hf hg σ x
    change f (galoisRepresentation ℓ A σ x) + g (galoisRepresentation ℓ A σ x) =
      galoisRepresentation ℓ B σ (f x + g x)
    rw [hf σ x, hg σ x, map_add]
  smul_mem' := by
    intro a f hf σ x
    change a • f (galoisRepresentation ℓ A σ x) = galoisRepresentation ℓ B σ (a • f x)
    rw [hf σ x, map_smul]

/-- Tate's integral homomorphism comparison over a finite field, at `ℓ ≠ char k`. -/
def TateTheoremStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
    ∀ (A B : Over (Spec (.of k))) [GrpObj A] [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B],
      ∃ Φ : (ℤ_[ℓ] ⊗[ℤ] Hom A B) ≃ₗ[ℤ_[ℓ]] tateModuleHomGal ℓ A B,
        ∀ f : Hom A B, (Φ ((1 : ℤ_[ℓ]) ⊗ₜ[ℤ] f)).1 = tateModuleMap (ℓ := ℓ) f.overHom

end Langlands.AbelianVariety
