import Langlands.Covering.KazhdanPatterson.PaddedCocycleFactors

/-! # Comparison of the padded and normalized Kazhdan–Patterson cocycles -/

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u

/-- The normalized padded pullback is the Kazhdan–Patterson cocycle with twist `c`, for `n` a
positive integer nonzero in `F` with `a ^ n = 1` on `A` and every `c` congruent to
`-1 + ∑_{i<j} t i * t j` modulo `n`: the padding formula of Kazhdan–Patterson, §0.1, printed
p. 43, with the modulus of printed p. 41. -/
def PaddedKPCocycleStatement : Prop :=
  ∀ {F A : Type u} [Field F] [CommGroup A] {r s : ℕ} (_ : 0 < r)
    (t : Fin (s + 1) → ℤ) (ht : ∑ i, t i = -1)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (hc' : (typeASteinbergProjection (r + s) F).ker ≤ Subgroup.center (TypeASteinbergGroup (r + s) F))
    (ρ : (typeASteinbergProjection r F).ker →* A) (ρ' : (typeASteinbergProjection (r + s) F).ker →* A)
    (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ),
    Function.Injective (typeATorusQuotientProjection r F) →
    (∀ x y, H x y * H y x = 1) →
    (∀ α x y, ρ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    (∀ α x y, ρ' (typeASteinbergDefect α x y) = H⁻¹ x y) →
    paddingExponent t ≡ c [ZMOD (n : ℤ)] →
    ∀ g h : GeneralLinear r F,
      paddedDeterminantCocycle (r := r) (s := s + 1) (steinbergBruhatSLCocycle hc' ρ' n hn hA) t ht (g, h) =
        steinbergKPCocycle hc ρ n hn hA H c (g, h)

end Langlands.KazhdanPatterson
