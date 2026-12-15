# Binary products and concatenated segment data

`SpehPair.prod T ha hb A B` is the normalized parabolic induction `A × B` from the standard
parabolic of the two-block shape `(a, b)` of `GL_(a+b)`. The module proves that it is a
functor in each factor (`prodMap`, `prodMap_surjective`, `prodIso`), that it is nonzero
(`prod_nontrivial`) and of finite length (`prod_hasFiniteLength`) for irreducible factors.

For two data of segment heads `d₁` and `d₂`, `pairDatum` lists the segments and heads of
`d₁` followed by those of `d₂`. Its multisegment is the sum of the two multisegments
(`pairDatum_multisegment`), it consists of segment heads, it is precedence ordered when no
segment of `d₁` precedes one of `d₂` (`pairDatum_isPrecedenceOrdered`), and its induced
representation is the product of the two induced representations (`pairDatumInducedIso`,
by the regrouping of ordered products, `Parabolic.OrderedProductRegroupingProof`).
`singleDatum Γ A` is the one-segment datum, with induced representation `A`.

These are the bookkeeping devices for the products `σ₁ × σ₂` of Mœglin–Waldspurger (1989),
§I.5, and of the standard modules of Zelevinsky's classification.
