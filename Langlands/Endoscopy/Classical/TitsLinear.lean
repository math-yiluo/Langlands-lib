import Langlands.Endoscopy.Classical.TitsBased
import Langlands.Endoscopy.GenericIntertwining.BlockModels

/-! # The type A formula on the standard block lifts of GL -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Linear

open GeneralLinear GenericIntertwining NormalizedIntertwining
open scoped Langlands.PadicField.CanonicalLocalField

universe u

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}

def frame (n : ℕ) : Frame .linear n F.Carrier (GeneralLinear n F.Carrier) where
  read g := g.val
  connected := ⊤
  both := false

def level (B : BlockShape n) : Levi .linear n where
  level i := -((B.indexEquiv.symm i).1.val : ℤ)
  galois := Signed.identity n
  extended := false

def action (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) : Signed n :=
  ⟨B.blockPermutation σ⁻¹, fun _ => false⟩

/-- Compare with the existing GL block model, including products with cancellations. -/
def BlockStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (n : ℕ) (B : BlockShape n),
    ∃ h : (frame F n).Realizes (level B) (BlockModels.standard F B) F.Carrier,
      ∀ σ : Equiv.Perm (Fin B.length),
        (level B).Relative (level (permutedShape B σ)) (action B σ) ∧
        (frame F n).Based (BlockModels.standard F B) (BlockModels.standard F (permutedShape B σ))
          (BlockModels.weyl F B σ).rep ∧
        (BlockModels.weyl F B σ).rep.val = matrix .linear F.Carrier (action B σ) ∧
        ∀ τ : Equiv.Perm (Fin B.length),
          action B (τ * σ) = (action (permutedShape B σ) τ).comp (action B σ) ∧
          Nonempty (Correction h (action B σ) (action (permutedShape B σ) τ)
            (BlockModels.weyl F B σ) (BlockModels.weyl F (permutedShape B σ) τ)
            (BlockModels.weyl F B (τ * σ)))

end Langlands.Endoscopy.ClassicalTits.Linear
