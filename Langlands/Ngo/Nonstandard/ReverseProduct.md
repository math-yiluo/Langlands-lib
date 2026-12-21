# Stable traces from local Lie identities

This is the product calculation for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8, following the argument of §8.7 with trivial character. The geometric inputs to the calculation are explicit.

Let $E$ be finite. For a family of [local factors](PlaceFactor.md) $(C_i,B_i)$, `ReverseProduct` specifies a global action of a commutative group scheme $P$ on a scheme $Y$ over $E$. It includes an equivalence between the global twist groupoid and $\prod_i C_i$. It also gives a [neutral sequence](NeutralSequence.md) with projection $P^0\to A^0$ and a finite surjection onto its kernel from the identity component of a group $G$ over $E$, using the identity scalar extension. The points of $G^0(E)$ are identified with $\prod_i B_i$. This formulation allows the local factors to come from different residue fields. It retains just the rational points of the local neutral groups in the product identification.

For a finite indexing set, the equivalence proves finiteness of the global twist groupoid. Multiplication of neutral orders in the sequence gives

$$
 |P^0(E)| = |A^0(E)|\,\big|\prod_i B_i\big|.
$$

`ReverseProduct.product` transfers the global stable mass through the equivalence and uses `PlaceFactor.prod_mass` to obtain the product of local masses times $|A^0(E)|$. `ReverseProduct.trace` applies the [stable trace formula](StableTrace.md) and gives the same expression for the trace under any identification of the coefficient field with $\mathbb C$.

For two such presentations indexed by the same paired places, `trace_eq_of_matches` assumes a finite surjection between the quotient neutral groups and matched stable Lie integrals at each place. The isogeny identifies the two quotient orders. Each local Lie identity identifies the corresponding normalized factors by `PairedPlace.matches_iff`. Multiplying and using injectivity of a coefficient field isomorphism proves equality of the original stable traces. The product decompositions, maps of group schemes and local identities are inputs to this result.
