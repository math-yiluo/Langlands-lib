# Root valuations under Weil restriction

For an affine group over a finite extension and a split torus in its Weil restriction, the
comparison via evaluation identifies the two character lattices, relative roots, rational
root groups and normalizers. This module applies those identifications to the valuation axioms
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition 6.1.2. It supplies the
root-valuation part of a comparison for Proposition 9.11.1(1).

`RootValuationTransport.pullback` evaluates an upstairs family on corresponding characters
and rational points and divides its depths by a positive scalar. The division is an order
isomorphism of `WithTop ℝ` that is additive and fixes infinity. The pullback intertwines
normalizer actions. It sends a translation by the scalar times the base-changed cocharacter
to the original translation.

`RootValuationTransport.pullback_isRootDatumValuation` transfers normalization and V0–V5. The rational point
bijection transports each filtration at depth `r` to the corresponding filtration at depth
`d * r`. This gives the cardinality and subgroup comparisons. The Weyl action and the
cocharacter action carry a reflection to the corresponding reflection. For V3, mapping a
commutator of generated subgroups along the group isomorphism maps it to the commutator of
the transported subgroups. The same map sends the union of generators on the right of V3
onto the upstairs union, since base change is additive on characters and the common positive
scale distributes over the depths. Additivity of division transports the double-root and
opposite-root identities.
