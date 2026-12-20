import Langlands.Endoscopy.CoTempered.InitialPair

/-! # Opposite standard embeddings and the paired derivatives -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Finsupp
open scoped Classical

universe u v a
variable {W : Type u} {T : Type v} {U : Type a}

/-- The singleton segment at positive integral exponent `k`. -/
def initialPoint (b : W) (k : ℕ) : W × ℤ × ℕ := (b, 2 * (k : ℤ), 1)

/-- Two singleton segments at each exponent from one through `k`. -/
def initialExtra (b : W) : ℕ → Multiset (W × ℤ × ℕ)
  | 0 => 0
  | k+1 => initialPoint b (k+1) ::ₘ initialPoint b (k+1) ::ₘ initialExtra b k

/-- The input about embeddings into inductions of opposite segments.
`emb` uses the positive segment labels, with the opposite operation understood
on every factor. The list is in the order of the inducing factors. -/
structure InitialOpposite (D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (res : U → T) (seg : U → Multiset (W × ℤ × ℕ))
    (emb : U → List (W × ℤ × ℕ) → T → Prop) : Prop where
  listed : ∀ q, ∃ l : List (W × ℤ × ℕ), (l : Multiset _) = seg q ∧
    l.Pairwise (fun s t => t.2.1 ≤ s.2.1) ∧ emb q l (res q)
  standard : ∀ q l t, (∀ s ∈ l, 0 < s.2.1) → l.Pairwise (fun s x => x.2.1 ≤ s.2.1) →
    emb q l t → seg q = (l : Multiset _) ∧ res q = t
  swap : ∀ q t l r b c (y k : ℕ), 0 < k → 2*k ≤ y →
    emb q (l ++ (c, (y : ℤ), y+1) :: initialPoint b k :: r) t →
    emb q (l ++ initialPoint b k :: (c, (y : ℤ), y+1) :: r) t
  remove : ∀ q t l b k, 0 < k → emb q (initialPoint b k :: l) t →
    ∃ p, single p 1 ≤ D' b (2*k+1) (single q 1) ∧ emb p l t

/-- The paired Jacquet operator has a constituent with the original
residual representation and with all the additional pairs removed. -/
def InitialPeelStatement : Prop :=
  ∀ {W : Type u} {T : Type v} {U : Type a} (D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (res : U → T) (seg : U → Multiset (W × ℤ × ℕ)) (emb : U → List (W × ℤ × ℕ) → T → Prop),
    InitialOpposite D' res seg emb →
    ∀ (Δ : Multiset (W × ℤ × ℕ)) (b : W) (k : ℕ) (q : U),
    (∀ s ∈ Δ, ∃ (c : W) (y : ℕ), 0 < y ∧ s = (c, (y : ℤ), y+1)) →
    seg q = Δ + initialExtra b k →
    ∃ p, single p 1 ≤ pairJacquet D' b k (single q 1) ∧ seg p = Δ ∧ res p = res q

end Langlands.Endoscopy.CoTempered
