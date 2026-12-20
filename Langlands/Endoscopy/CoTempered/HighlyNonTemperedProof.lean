import Langlands.Endoscopy.CoTempered.HighlyNonTempered

/-! # Proof of Lemma 6.4.2 of AGIKMS on the actual maximal induction -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet

universe u v w i g r o a l

section
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x} (N : p.Counts)
  {Λ : Type l} (S : StandardModules.{g,r,l} Λ) (ρ : Λ) (a b : ℕ+)

/-- Existence and the count in Lemma 6.4.2 for one residual class `c`. -/
theorem exists_highlyNonTempered_of_inputs (hI : ExistenceInputs N S ρ a b) (c : p.Class)
    (m₀ : HalfMultisegment Λ) (K₀ : LocalGroup.{g}) (τ₀ : K₀.Irr.{g,r})
    (h₀ : S.IsStandardModule c.val m₀ τ₀) :
    (∃ s : N.Summand c.val, S.IsHighlyNonTempered (N.label c.val s) ρ a b m₀ τ₀) ∧
    (Even (b : ℕ) → ∀ s₁ s₂ : N.Summand c.val,
      S.IsHighlyNonTempered (N.label c.val s₁) ρ a b m₀ τ₀ →
      S.IsHighlyNonTempered (N.label c.val s₂) ρ a b m₀ τ₀ → s₁ = s₂) ∧
    {s : N.Summand c.val | S.IsHighlyNonTempered (N.label c.val s) ρ a b m₀ τ₀}.encard ≤ 2 := by
  refine ⟨?_, ?_⟩
  · have hex : ∃ (K' : LocalGroup.{g}) (τ : K'.Irr.{g,r}), S.HNTTempered ρ a b τ₀ τ := by
      by_cases hb : Even (b : ℕ)
      · exact ⟨K₀, τ₀, h₀.2.1, fun _ => rfl, fun h => absurd hb h⟩
      · exact (hI.central c m₀ K₀ τ₀ h₀ hb).1
    obtain ⟨K', τ, hτ⟩ := hex
    obtain ⟨s, hs⟩ := (hI.tadic c m₀ K₀ τ₀ h₀ K' τ hτ.1).2 hτ
    exact ⟨s, K', τ, hτ, hI.ag _ _ _ _ (h₀.1.hnt ρ a b) hτ.1 hs⟩
  · let H := {s : N.Summand c.val | S.IsHighlyNonTempered (N.label c.val s) ρ a b m₀ τ₀}
    let T := {y : Σ K' : LocalGroup.{g}, K'.Irr.{g,r} | S.HNTTempered ρ a b τ₀ y.2}
    -- Choose a witness only for each marked summand in H.
    have key : ∀ s : H, ∃ y : T, S.Embeds (N.label c.val s.val) (m₀.hnt ρ a b) y.val.2 := by
      rintro ⟨s, K', τ, hτ, hs⟩
      exact ⟨⟨⟨K', τ⟩, hτ⟩, hI.sub _ _ _ _ hs⟩
    choose f hf using key
    have hinj : Function.Injective f := by
      intro s₁ s₂ he
      have h₁ := hf s₁
      rw [he] at h₁
      exact Subtype.ext ((hI.tadic c m₀ K₀ τ₀ h₀ _ _ (f s₂).property.1).1 _ _ h₁ (hf s₂))
    have hcard : H.encard ≤ T.encard := Function.Embedding.encard_le (⟨f, hinj⟩ : H ↪ T)
    by_cases hb : Even (b : ℕ)
    · have hT : T.encard ≤ 1 := by
        apply Set.encard_le_one_iff.mpr
        intro y₁ y₂ h₁ h₂
        exact (h₁.2.1 hb).trans (h₂.2.1 hb).symm
      have hH := hcard.trans hT
      exact ⟨fun _ => Set.encard_le_one_iff.mp hH, hH.trans one_le_two⟩
    · exact ⟨fun h => absurd h hb, hcard.trans (hI.central c m₀ K₀ τ₀ h₀ hb).2⟩

end

/-- **AGIKMS Lemma 6.4.2.** Existence, split inclusion and count over each inducing occurrence. -/
theorem highlyNonTemperedExistence :
    HighlyNonTemperedExistenceStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ K B D R x p _ N split Λ S ρ a b hI j m₀ K₀ τ₀ h₀
  let c := (B.packet p.residual).toSupport j
  have core := exists_highlyNonTempered_of_inputs N S ρ a b hI c m₀ K₀ τ₀ h₀
  have T := split c
  exact ⟨core.1.imp (fun s hs => ⟨hs, T.inc s, T.proj s, T.retract s⟩), core.2⟩

end Langlands.Endoscopy.CoTempered
