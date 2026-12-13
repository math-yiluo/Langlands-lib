import Langlands.BaseChange.Unitary.SimilitudeIwahoriMonomial

/-! # The two-cell and factorization conditions for Iwahori reflections -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- Every Iwahori element is a product of an element conjugated into the Iwahori by
`a` and one conjugated into the Iwahori by `s⁻¹`. -/
def HasIwahoriCompressionFactorization (a s : C.G) : Prop :=
  ∀ k ∈ C.iwahori, ∃ l r : C.G, k = l * r ∧
    a * l * a⁻¹ ∈ C.iwahori ∧ s⁻¹ * r * s ∈ C.iwahori

/-- The two-cell condition for conjugation by `s⁻¹`. -/
def HasIwahoriTwoCell (s k : C.G) : Prop :=
  s⁻¹ * k * s ∈ C.iwahori ∨
    ∃ a ∈ C.iwahori, ∃ b ∈ C.iwahori, s⁻¹ * k * s = a * s * b

/-- The monomial involutions whose two-cell and factorization properties allow
injectivity of Iwahori compression to propagate along products. -/
def iwahoriReflections (π : Sˣ) : Set C.G :=
  {s | s ∈ C.monomialSubgroup π ∧ s * s = 1 ∧
    (∀ k ∈ C.iwahori, C.HasIwahoriTwoCell s k) ∧
    ∀ a ∈ C.monomialSubgroup π, C.HasIwahoriCompressionFactorization a s ∨
      C.HasIwahoriCompressionFactorization (a * s) s}

theorem closure_iwahoriReflections_le (π : Sˣ) :
    Subgroup.closure (C.iwahoriReflections π) ≤ C.monomialSubgroup π := by
  rw [Subgroup.closure_le]
  exact fun _ h => h.1

/-- It suffices to check the two-cell and factorization properties on root pieces
whose right complements conjugate into the Iwahori. -/
theorem mem_iwahoriReflections_of_rootPieces (π : Sˣ) {s : C.G}
    (hs : s ∈ C.monomialSubgroup π) (hsq : s * s = 1) (U : Set C.G)
    (hdecomp : ∀ k ∈ C.iwahori, ∃ u ∈ U, ∃ r : C.G, k = u * r ∧
      s⁻¹ * r * s ∈ C.iwahori)
    (hcell : ∀ u ∈ U, C.HasIwahoriTwoCell s u)
    (hconj : ∀ a ∈ C.monomialSubgroup π, (∀ u ∈ U, a * u * a⁻¹ ∈ C.iwahori) ∨
      ∀ u ∈ U, (a * s) * u * (a * s)⁻¹ ∈ C.iwahori) :
    s ∈ C.iwahoriReflections π := by
  refine ⟨hs, hsq, ?_, ?_⟩
  · intro k hk
    obtain ⟨u, hu, r, rfl, hr⟩ := hdecomp k hk
    have hmul : s⁻¹ * (u * r) * s = (s⁻¹ * u * s) * (s⁻¹ * r * s) := by
      simp [mul_assoc]
    rcases hcell u hu with h | ⟨a, ha, b, hb, he⟩
    · exact Or.inl (hmul.symm ▸ mul_mem h hr)
    · exact Or.inr ⟨a, ha, b * (s⁻¹ * r * s), mul_mem hb hr, by rw [hmul, he, mul_assoc]⟩
  · intro a ha
    have hfac (b : C.G) (h : ∀ u ∈ U, b * u * b⁻¹ ∈ C.iwahori) :
        C.HasIwahoriCompressionFactorization b s := by
      intro k hk
      obtain ⟨u, hu, r, he, hr⟩ := hdecomp k hk
      exact ⟨u, r, he, h u hu, hr⟩
    exact (hconj a ha).imp (hfac a) (hfac (a * s))

end Langlands.BaseChange.Unitary.SimilitudeModel
