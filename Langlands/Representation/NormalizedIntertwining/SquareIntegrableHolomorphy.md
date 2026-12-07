# Normalized operators for square-integrable blocks above −1

Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989), §I.1 (2),
show that the normalized operator N(w, π, s) is holomorphic, with nonzero
values, when the blocks are tempered and Re(s_a − s_b) ≥ 0 for every
inversion (a, b) of w. For square-integrable blocks this module allows
real parts of differences down to −1. The results are of the kind used
in the proof of Lemma I.8 of that paper. Here an inversion of a
permutation w is a pair (a, b) with a < b and w(b) < w(a), as in
`permutationInversions`.

All four theorems assume the normalized cocycle relation
`NormalizedCocycleStatement`. Each theorem except the bijectivity
criterion also assumes holomorphy and nonvanishing of normalized
operators for tempered blocks on the closed positive chamber,
`TemperedHolomorphyStatement`. Every theorem other than the bijectivity
criterion takes blocks that are irreducible, admissible, unitarizable
and square-integrable modulo the center. The bijectivity criterion needs
only irreducible admissible blocks.

## Statements

- `normalizedHolomorphic_of_neg_one_lt`: N(σ, π, ·) is holomorphic at s
  if −1 < Re(s_a − s_b) for every inversion (a, b) of σ.
- `normalizedValue_bijective_of_inverse_holomorphic`: suppose that
  N(σ⁻¹, σπ, ·) is holomorphic at σs and N(σ, σ⁻¹σπ, ·) is holomorphic at
  σ⁻¹σs. Then every value of N(σ, π, ·) at s, that is, the value at s of
  a normalized presentation regular at s, is bijective.
- `normalizedValue_bijective_of_abs_lt_one`: every value of N(σ, π, ·)
  at s is bijective if |Re(s_a − s_b)| < 1 for every inversion (a, b)
  of σ.
- `normalizedValue_ne_zero_of_neg_one_lt`: every value of N(σ, π, ·) at
  s is nonzero if −1 < Re(s_a − s_b) for all indices a < b.

## Proofs

**Holomorphy.** The Library theorem `normalized_holomorphic_of_adjacent`
derives holomorphy of N(σ, π, ·) at s, given the cocycle relation. Its
hypotheses are a pointwise predicate on blocks, a condition C on real
parts of differences, and holomorphy for adjacent transpositions (i j)
of blocks satisfying the predicate whenever C holds for Re(s_i − s_j).
It then concludes when C holds on all inversions of σ. Here the
predicate is unitarizable and square-integrable, and C(x) is −1 < x. The
adjacent case is `adjacentSwap_normalizedHolomorphic_of_neg_one_lt` in
`AdjacentStripHolomorphy`.

**Bijectivity criterion.** Take presentations of N(σ⁻¹, σπ, ·) regular at
σs and of N(σ, σ⁻¹σπ, ·) regular at σ⁻¹σs. The Library theorem
`bijective_comp_of_product_eq_one` says the following. If two
permutations have product one, then by the cocycle relation the composite
of their regular values is a value of the identity operator, hence
bijective. It applies to σ followed by σ⁻¹ and to σ⁻¹ followed by σ. Let
f, g and h be the values of N(σ, π, ·) at s, of N(σ⁻¹, σπ, ·) at σs and
of N(σ, σ⁻¹σπ, ·) at σ⁻¹σs.
Then g ∘ f and h ∘ g are bijective. So g is injective, f is injective,
and f is surjective, since g(f(x)) = g(y) for some x gives f(x) = y.

**Bijectivity when |Re(s_a − s_b)| < 1.** If (a, b) is an inversion of σ⁻¹
for the permuted blocks σπ, then (σ⁻¹ b, σ⁻¹ a) is an inversion of σ. So
the real parts of the differences of σs on the inversions of σ⁻¹ are
negatives of differences of s on inversions of σ, and lie above −1. The
differences of σ⁻¹σs on the inversions of σ are those of s. The
holomorphy theorem applies to both operators, and the bijectivity
criterion concludes.

**Nonvanishing.** Sort the indices by decreasing real part of s. That
is, let u = `Tuple.sort` of a ↦ −Re s_a, so that a ↦ Re s_{u(a)} is
antitone, and set v = u⁻¹. For an inversion (a, b) of v, the sorting
gives Re s_a ≤ Re s_b, so −1 < Re(s_a − s_b) ≤ 0. Hence N(v, π, ·) is
holomorphic at s with bijective values. Write σ = τ v. The parameter vs
has coordinates s_{u(a)}, with antitone real parts, so the tempered
statement applies to N(τ, vπ, ·) at vs. Square-integrable blocks are
tempered (`Unramified.isTempered_of_isSquareIntegrable`). It gives a
presentation regular at vs whose value is nonzero. The Library theorem
`value_eq_comp_of_normalized` writes the value of N(σ, π, ·) at s as the
value of N(τ, vπ, ·) at vs composed with the value of N(v, π, ·) at s. If
the former vanished, the value of N(τ) would vanish on the image of the
value of N(v), which is everything. That contradicts nonvanishing.
