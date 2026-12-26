# Order of a faithful based action on a simply connected root datum

Let `D` be a based root datum whose coroots span the cocharacter lattice over
`ℤ`. This module bounds the order of a finite group that acts faithfully on
`D` by automorphisms preserving the simple roots.

- `mem_simple_iff_of_image_eq`: if an automorphism `a` maps the set of simple
  roots `D.simple` onto itself, then `i` is simple exactly when
  `a.indexEquiv i` is simple.
- `card_le_factorial_of_based`: assume `D.datum.corootSpan ℤ = ⊤`. Let
  `σ : Γ →* D.datum.Aut` be injective, with `Γ` finite, and let every
  `σ g` preserve the simple roots. Then `Nat.card Γ` is at most `r!`, where
  `r` is the rank of the character lattice `D.X`.
- `not_dvd_card_of_based`: under the same hypotheses, if `r ≤ n` and
  `n! < p`, then `p` does not divide `Nat.card Γ`.

## Proof

Since the coroots span the cocharacters, the fundamental weights form a basis
of the characters indexed by the simple roots
(`Langlands.RootDatum.fundamentalWeightBasis`). An automorphism that
preserves the simple roots maps each fundamental weight to the fundamental
weight of the permuted simple root
(`Langlands.RootDatum.fundamentalWeightBasis_aut`). So the action of `σ g`
on characters is determined by the permutation of the simple roots that it
induces. An automorphism of the root datum is determined by its action on
characters (`RootPairing.Equiv.weightHom_injective`), and `σ` is injective.
So `g` is determined by that permutation. This gives an injection of `Γ` into
the permutations of the simple roots, a set of `r` elements because the
fundamental weights form a basis. Hence `Nat.card Γ ≤ r!`.

For the last statement: if `p` divided `Nat.card Γ`, which is positive, then
`p ≤ Nat.card Γ ≤ r! ≤ n! < p`.
