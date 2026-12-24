# Comparing Tits words with the canonical section

`titsWordComparison` proves `TitsWordComparisonStatement`. The argument uses
the reduced expressions of Langlands and Shelstad, *On the definition of
transfer factors* (1987), §2.1, for the Galois comparison needed in §2.3.
`IsCanonicalTitsSection` supplies the properties of the section `n`, including
the sign formula of Lemma 2.1.A. The assertions about rational splittings take
`SimpleTitsComparisonStatement` as a hypothesis.

## Weyl action

Choose a minimal word for `w` and express `n(w)` as the corresponding product
of pinned lifts. By induction on the word, the homomorphism `weylAction`
sends this product to the weight action of the product of reflections. Each
step uses `weylAction_titsNormalizerPoint` for the first letter and compares
the underlying linear maps.

## Image of the section

A witness to `IsTitsElement` supplies a minimal word and a list of points
related to it letter by letter. In characteristic different from two, the
rank-one hypothesis forces each point to be the pinned lift. Induction on
`List.Forall₂` therefore identifies the product with `n(w)`.

In characteristic two a letter may also give the identity. Since `−1 = 1`
in the unit group, all the coroot factors in the sign formula are trivial,
so the section is multiplicative on points. The empty word gives `n(1) = 1`.
Each singleton word is minimal because its reflection negates its own root,
which pairs with its coroot to give `2` in the **integer** lattice pairing.
Thus each pinned lift is the section at its simple reflection. Induction on
`List.Forall₂` now either multiplies the index by that reflection or keeps
the index unchanged for a trivial letter. This proves membership in the image
without requiring the resulting index to equal the original `w`.

## Galois transport

The action of `σ` preserves the base, so it maps a word to a word on the
same support. By `StarActionIndependence.conjAut_reflection` and induction,
the resulting Weyl product is the conjugate by the action of `σ` on the root
datum. Applying the same argument with the inverse automorphism transports
any competing word back to a word for `w` of the same length. This proves
minimality of the transported word. Finally, the rank-one Galois comparison
extends to products by induction, using multiplicativity of `basePoints`
and of the Galois action. The two minimal words give the required equality
for the canonical section.
