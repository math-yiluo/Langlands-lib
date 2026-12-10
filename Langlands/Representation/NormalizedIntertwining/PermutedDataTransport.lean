import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport
import Langlands.Representation.NormalizedIntertwining.Normalized

/-!
# Induced representations along permuted and equal data

Elementary facts about the spaces `I(ρ, s)` of `induced` and the data `(B, ρ, s)` they are built
from: extensionality through `inducedEval`, the casts of `inducedCast` along equal data, iterated
permutations of shapes, blocks and parameters, and the comparison of ranges of two typings of a
normalized operator whose target data agree only after unfolding a product of permutations.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open _root_.CategoryTheory GeneralLinear HarmonicAnalysis

universe uF uV

section Induced

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

theorem induced_ext {n : ℕ} {D : BlockShape n} {ρ : Blocks.{uF, uV} T D} {s : Fin D.length → ℂ}
    {f f' : induced T D ρ s} (h : ∀ g, inducedEval f g = inducedEval f' g) : f = f' := by
  let := T.topology
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact h g

theorem inducedCast_heq {N : ℕ} {B D : BlockShape N} (h : B = D)
    {ρ : Blocks.{uF, uV} T B} {τ' : Blocks.{uF, uV} T D} (hρ : HEq ρ τ')
    {s : Fin B.length → ℂ} {t : Fin D.length → ℂ} (hst : HEq s t) (f : induced T B ρ s) :
    HEq (inducedCast T h hρ hst f) f := by
  subst D
  have hρ' := eq_of_heq hρ
  subst τ'
  have hst' := eq_of_heq hst
  subst t
  rfl

theorem exists_heq_induced {N : ℕ} {B B' : BlockShape N} (h : B = B')
    {ρ : Blocks.{uF, uV} T B} {ρ' : Blocks.{uF, uV} T B'} (hρ : HEq ρ ρ')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s') (x : induced T B ρ s) :
    ∃ x' : induced T B' ρ' s', HEq x x' := by
  subst h
  cases hρ
  cases hs
  exact ⟨x, HEq.rfl⟩

end Induced


section Apply

theorem heq_apply_of_heq {N : ℕ} {κ : Type} {D D' : BlockShape N} (h : D = D')
    {s : (κ → ℂ) → Fin D.length → ℂ} {s' : (κ → ℂ) → Fin D'.length → ℂ} (hs : HEq s s')
    (t : κ → ℂ) : HEq (s t) (s' t) := by
  subst h
  cases hs
  rfl

end Apply

section Nested

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}
  (S : BlockShape N) (a : Equiv.Perm (Fin S.length))
  (b : Equiv.Perm (Fin (permutedShape S a).length))

theorem permutedShape_permutedShape :
    permutedShape (permutedShape S a) b =
      permutedShape S ((show Equiv.Perm (Fin S.length) from b) * a) :=
  rfl

theorem permutedBlocks_permutedBlocks (π : Blocks.{uF, uV} T S) :
    HEq (permutedBlocks b (permutedBlocks a π))
      (permutedBlocks ((show Equiv.Perm (Fin S.length) from b) * a) π) :=
  HEq.rfl

theorem permutedParameter_permutedParameter (s : Fin S.length → ℂ) :
    HEq (permutedParameter b (permutedParameter a s))
      (permutedParameter (B := S) ((show Equiv.Perm (Fin S.length) from b) * a) s) :=
  HEq.rfl

end Nested


section Range

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "𝕋" => F.canonicalTopologicalData

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 8000000 in
/-- Pointwise equality of ranges in the natural typing of `N(w, w'π, ·)` gives equality of
ranges in the typing with target `(ww')π`. -/
theorem range_eq_of_natural
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} {B : BlockShape N} (π : Blocks.{uF, max uF uV} 𝕋 B)
    (w' w : Equiv.Perm (Fin B.length)) {ι : Type} [Fintype ι]
    (θ : (ι → ℂ) → Fin B.length → ℂ) (t : ι → ℂ)
    (h₀ : ∀ (A₂ : InducedMap 𝕋 (permutedShape B w') (permutedBlocks w' π)
        (permutedParameter w' (θ t)) (B' := permutedShape (permutedShape B w') w)
        (permutedBlocks (B := permutedShape B w') w (permutedBlocks w' π))
        (permutedParameter (B := permutedShape B w') w (permutedParameter w' (θ t))))
      (A₃ : InducedMap 𝕋 B π (θ t) (permutedBlocks (w * w') π) (permutedParameter (w * w') (θ t))),
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') w (permutedBlocks w' π)) (fun t => permutedParameter w' (θ t)))
          t A₂ →
      IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (w * w') π) θ) t A₃ →
      (∀ f, ∃ x, ∀ g, inducedEval (A₂ x) g = inducedEval (A₃ f) g) ∧
        (∀ x, ∃ f, ∀ g, inducedEval (A₂ x) g = inducedEval (A₃ f) g))
    (A₂ : InducedMap 𝕋 (permutedShape B w') (permutedBlocks w' π)
      (permutedParameter w' (θ t)) (permutedBlocks (w * w') π) (permutedParameter (w * w') (θ t)))
    (A₃ : InducedMap 𝕋 B π (θ t) (permutedBlocks (w * w') π) (permutedParameter (w * w') (θ t)))
    (hA₂ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν
        (B := permutedShape B w') w (permutedBlocks w' π)) (fun t => permutedParameter w' (θ t)) :
      RationalFamily (permutedBlocks w' π) (permutedBlocks (w * w') π)
        (fun t => permutedParameter w' (θ t)) (fun t => permutedParameter (w * w') (θ t)) → Prop)
        t A₂)
    (hA₃ : IsValueAt (IsRestrictedPresentation (IsNormalizedPresentation F ψ ν (w * w') π) θ) t A₃) :
    letI := (𝕋).topology
    A₂.range = A₃.range := by
  let := (𝕋).topology
  have h := h₀ A₂ A₃ hA₂ hA₃
  apply Subrepresentation.toSubmodule_injective
  ext z
  change (∃ x, A₂ x = z) ↔ (∃ f, A₃ f = z)
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, hf⟩ := h.2 x
    exact ⟨f, (induced_ext 𝕋 hf).symm⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨x, hx⟩ := h.1 f
    exact ⟨x, induced_ext 𝕋 hx⟩

end Range

end Langlands.NormalizedIntertwining
