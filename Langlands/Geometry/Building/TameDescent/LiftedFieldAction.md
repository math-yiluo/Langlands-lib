# Coefficient actions on an upper building

This module supplies the field and point actions used to compare two lifts in
`TameLiftedEmbeddingStatement`. Write $L$ for the maximal unramified extension
of the local field $l$. The comparison requires automorphisms of $L$ over $F$
that need not fix $l$ pointwise.

`order_invariant` applies `MaximalUnramified.valuation_invariant_of_pow` with
exponent one and passes from the valuation to its integer order. For a Galois
extension $l/F$, `lift_aut` lifts an automorphism of $l/F$ to a separable
closure of $l$, also a separable closure of $F$. By
`inertiaFixedField_eq_adjoin_teichSet`, $L$ is generated over $l$ by the
specified roots of unity. The lift preserves their defining power equations
and carries $l$ to itself. Restriction gives an $F$-endomorphism of $L$, which
is bijective by algebraicity.

For an extension $E/F$ and an identification $f:H\simeq G_E$, `act` transports
coefficient conjugation to $H(E)$. Suppose the integer valuation admits an
element of order one and is invariant under the field actions. The proof of
`exists_action` uses `exists_chartIso_of_fieldIso` with the scalar structure
twisted by the automorphism, identifying its point map by
`galoisDescentIso_baseChangeBasePoint`. Choose the resulting building
permutations. Their products and identity have the required point maps, so
uniqueness by `IntegerValuationBuildingData.chartIso_eq` gives the action laws.

The last lemmas express these formulas in a tower $F\subset E\subset L$.
`act_tower` identifies the action over $E$ on the iterated base change.
`act_over` conjugates it through the comparison of the two group schemes
over $L$. `map_lift` expresses extension of an $E$-point using the inverse
tower isomorphism. These are consequences of functoriality of the rational
point maps and their compatibility with scalar extension and conjugation.
