import Langlands.Endoscopy.CoTempered.JacquetInsertion

/-! # Insertion with a short block on the removal line -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.NegativePacking JacquetSegments JacquetInsertion
open SmoothRep
universe g r l a v

/-- The extra doubled translates are harmless when their line differs or
when their Arthur length is strictly smaller than the removal length. -/
theorem JacquetInsertion.below_hnt_of_short {Λ : Type l} {ρ δ : Λ} {d : ℕ}
    {m : HalfMultisegment Λ} (h : Below ρ d m) (b n : ℕ+) (hn : δ ≠ ρ ∨ (n : ℕ) < d) :
    Below ρ d (m.hnt δ b n) := by
  intro j hj hs
  rcases Multiset.mem_add.mp hj with hj | hj
  · exact h j hj hs
  · simp only [HalfMultisegment.doubled, two_nsmul, Multiset.mem_add, or_self,
      Multiset.mem_map] at hj
    obtain ⟨i,_,rfl⟩ := hj
    have hd := hn.resolve_left (fun hne => hne hs)
    change ((((n : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ℝ) - (b : ℕ) + 1) / 2 < _
    push_cast
    have hb : (1 : ℝ) ≤ (b : ℕ) := by exact_mod_cast b.pos
    have hnd : ((n : ℕ) : ℝ) < d := by exact_mod_cast hd
    linarith [Nat.cast_nonneg (α := ℝ) i]

/-- Insert the ordered negative product when the entire retained multisegment
starts strictly lower on the removal line. The two standard modules share `τ`. -/
def MixedInsertionStatement : Prop :=
  ∀ {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {G G' K : LocalGroup.{g}}
    (π : G.Irr.{g,r}) (π' : G'.Irr.{g,r}) (τ : K.Irr.{g,r})
    (m : HalfMultisegment Λ) (ρ : Λ) (d k s : ℕ),
    Below ρ d m → S.IsStandardModule π (m + removed ρ d k s) τ →
    S.IsStandardModule π' m τ → ∀ M : Model.{g,r,l,a,v} S G π' τ m ρ d k s,
      ∃ f : (G.model π).representation.IntertwiningMap (M.Y 0).representation, Function.Injective f

/-- Recover the distinct-line form by moving the doubled translates past the
removed part in the multiset. -/
theorem JacquetInsertion.of_mixed (h : MixedInsertionStatement.{g,r,l,a,v}) :
    JacquetInsertionStatement.{g,r,l,a,v} := by
  intro Λ S G G' K π π' τ m ρ δ d k s b n _ _ diff below big small M
  rw [JacquetSegments.hnt (ρ := ρ) (d := d) (k := k) (s := s) (m' := m) rfl] at big
  exact h π π' τ _ ρ d k s (below_hnt_of_short below b n (.inl diff)) big small M

end Langlands.Endoscopy.CoTempered
