# Removing the auxiliary places from a stable product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6.2 and 8.6.7–8, transports the distinguished local action along an equivariant isomorphism and cancels the other places in the product formula of Corollary 8.4.4. Section 8.8.7 invokes this argument in the nonstandard setting. This module proves a version for the trivial character and scheme actions in which the auxiliary places are geometric torsors and the remaining common factor comes from an isogeny. The product equality and the geometric inputs are hypotheses. No trace comparison, global construction of the actions or decomposition of a Picard stack is asserted here.

For a finite extension $E/k$ of degree $n$, `LocalModel` gives a group and space over $E$ with isomorphisms from the two pullbacks compatible with the actions. `LocalModel.finite_twists` transports finiteness of the degree-$n$ groupoid, first through `extensionTwistsEquiv` and then through the inverse of `schemeTwistsOfIso`.

An `AuxiliaryPlace` has its own finite residue field over $E$. Its geometric action is simply transitive on a nonempty set. Applying `stableCard_of_torsor` to the geometric Frobenius gives a finite twist groupoid and `AuxiliaryPlace.count_eq_one`.

For a distinguished model $L$, an extra commutative group scheme $A$ over $E$ and any finite family $V$ of auxiliary places, `LocalModel.product` is
$$
  \#A^0(E)\,\#G^0(E)\,c(L)\prod_i c(V_i),
$$
where $c$ denotes groupoid cardinality with constant weight one. By `stableDegreeMass_eq_of_iso` and the torsor computation, `product_eq` reduces this to $\#A^0(E)$ times the original degree mass. A finite surjective map $A^0\to B^0$ identifies the two extra orders by `neutralOrder_eq_of_isogeny`. Their positivity allows cancellation in $\mathbb C$. Thus `degreeMass_eq_of_product` recovers equality of the two normalized degree masses. The distinguished neutral orders remain part of the masses and need not be assumed equal.
