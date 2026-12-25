import Langlands.Endoscopy.CoTempered.MixedKeyChange

/-! # Proof of the scalar of a factor comparison for a key change -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable MixedComparisonKeys
universe t v k i g r o a uF uV

/-- `KeyChangeScalarStatement`: the signed identity on the cuts of a key change
holds exactly when the scalar of the factor comparison is the sign of the key change. -/
theorem keyChangeScalar : KeyChangeScalarStatement.{t,v,k,i,g,r,o,a,uF,uV} := by
  intro V _ _ K B D ℓ _ Q H a b P P' ea eb β X F₀ h1 hn
  constructor
  · intro hS
    obtain ⟨f, t, hm, hne⟩ := hn
    have h₁ := X.terminal f
    have h₂ := hS f t hm
    have h₃ := F₀.compare (eb ▸ t)
    have h₄ := h1 f t hm
    subst ea eb
    rw [h₂, h₃, h₄] at h₁
    exact mul_right_cancel₀ hne h₁
  · intro hβ
    subst ea eb
    intro f t hm
    rw [X.terminal f, h1 f t hm, ← hβ]
    exact (F₀.compare t).symm

end Langlands.Endoscopy.CoTempered
