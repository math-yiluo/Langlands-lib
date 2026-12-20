import Langlands.Endoscopy.CoTempered.MixedCharacter

/-! # Neighboring lengths of the tempered base in the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open MixedReplacement
universe w v j

/-- Transfer the two neighbor tests of Lemma 7.1.3 to the tempered label
inside the mixed standard module. The value away from the mixed string and
the descent at or above its top are supplied separately. -/
def MixedNeighborsStatement : Prop :=
  MixedReplacementStatement.{w} →
  ∀ {W : Type w} [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (S : DerivativeSystem.{w,v} W) (T : Setting.{w,v,j} S) (π : T.Summand)
    (C : StarChain φ p) (dual : W → W) (hρ : dual C.ρ = C.ρ) (hg : dual T.b = T.b)
    (σ' τ : S.Rep),
    S.Criterion → T.Inputs → T.IsHNT π → T.φ₀ = φ → C.CaseC →
    (∀ z ∈ φ, dual z.1 = z.1) →
    S.param σ' = natBlocks (C.mixed dual (T.b,⟨T.n,T.n_pos⟩) hρ hg).blocks.base →
    (∀ c e, (c,e) ∈ S.param σ' → S.gen σ' c e =
      JacquetBlocks.shifted (S.gen T.σ₀) C.ρ (C.d+2) C.t c e) →
    S.param τ = S.param σ' + Multiset.replicate 2 (T.b,T.n) →
    (∀ c e, (c,e) ∈ S.param σ' → S.gen τ c e = S.gen σ' c e) →
    ((T.b ≠ C.ρ ∨ T.n < C.d) → S.gen τ T.b T.n = S.gen (T.dual π) T.b T.n) →
    (T.b = C.ρ → C.d < C.t → C.t ≤ T.n → S.chain T.b T.n ((T.n-(C.t-2))/2) τ ≠ none) →
    (T.n < upperNeighbor (S.param σ') T.b T.n →
      S.chain T.b (upperNeighbor (S.param σ') T.b T.n)
        ((upperNeighbor (S.param σ') T.b T.n - T.n)/2) σ' ≠ none →
      S.chain T.b (upperNeighbor (S.param σ') T.b T.n)
        ((upperNeighbor (S.param σ') T.b T.n - T.n)/2) τ ≠ none) ∧
    (¬(T.b = C.ρ ∧ C.t = C.d ∧ C.d ≤ T.n) →
      (∀ e, (T.b,e) ∈ S.param σ' → e < T.n) →
      S.chain T.b T.n ((T.n - lowerNeighbor (S.param σ') T.b T.n)/2) τ ≠ none) ∧
    (¬Even T.n → (∀ e, (T.b,e) ∉ S.param σ') → S.gen τ T.b T.n = S.gen (T.dual π) T.b T.n)

end Langlands.Endoscopy.CoTempered
