# Irreducible images from a positive detection threshold

Module `Langlands.Representation.Classification.CommonImageThreshold`.

## Statement

`Langlands.Classification.isIrreducible_image_of_threshold`. Let `G` be a topological
group, `H` a monoid and `F` a functor from smooth complex representations of `G` to
algebraic representations of `H` that preserves epimorphisms and monomorphisms. Assume
`F` is exact in the middle on the canonical short exact sequence
`0 → S → I → I/S → 0` of every subrepresentation `S` of a smooth representation `I`
(hypothesis `hexact`). Let `A`, `B` be smooth representations, `τ` a representation of
`H` and `m > 0` such that

- `τ` occurs exactly `m` times in a composition series of `F A`
  (`HasJordanHolderMultiplicity (F.obj A) τ m`).
- For every nonzero surjection `A → P`, every composition-series count of `τ` in `F P`
  is at least `m`.
- For every nonzero injection `P → B`, every composition-series count of `τ` in `F P`
  is at least `m`.

Then for every nonzero intertwiner `f : A → B` the actual image `SmoothRep.image f` is
irreducible.

## Proof

Let `I` be the image of `f`, with the corestriction `q : A → I` (surjective, nonzero)
and the inclusion `j : I → B`. Since `F q` is surjective, the short exact sequence
`0 → ker F q → F A → F I → 0` and `jordanHolderShortExactDecomposition` give a count
`m_I ≤ m` of `τ` in `F I`. If `S` is an invariant subspace of `I` other than `⊥` and `⊤`,
put `P = S` and `Q = I/S`. Then `P → I → B` is a nonzero injection and `A → I → Q` a
nonzero surjection. Exactness of `F` on `0 → P → I → Q → 0`, with `F` injective on `P → I`
and surjective on `I → Q`, gives counts `m_P + m_Q = m_I` by
`jordanHolderShortExactDecomposition`. The two hypotheses give `m ≤ m_P` and `m ≤ m_Q`,
so `2m ≤ m_I ≤ m`, contradicting `m > 0`. The image is nonzero because `q ≠ 0`, so it is
irreducible.

## Provenance

This variant of `Langlands.Classification.commonImageMultiplicityOne` uses the count in
`F A` as a lower bound for both detection hypotheses. Its argument abstracts the multiplicity
comparison in the proof of Lemma 5.6 of Silberger, *The Langlands quotient theorem for p-adic
groups*, Math. Ann. 236 (1978).
