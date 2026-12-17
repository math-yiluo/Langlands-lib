# Stable products under scalar extension and equivariant isomorphism

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.6.2 and 8.6.8 use equivariant isomorphisms of affine Springer fibres after scalar extension. Section 8.8.7 invokes this argument for the nonstandard comparison. This module implements the transport of the stable count for scheme actions. Existence of the geometric isomorphisms is a separate input.

Let $G$ be a commutative group scheme acting on $X$ over a finite field $k$, both locally of finite type. For a finite extension $E/k$ of degree $n$, `ExtensionTwists` is the twist groupoid for the pullback action on $X_E$. The equivalence `extensionTwistsEquiv` identifies it with `DegreeTwists` at degree $n$ by `degreeTwists`, using equality on the action morphism to recognize the canonical pullback action.

`neutralOrder` is $\#G^0(E)$. By `degreeNeutral` this equals the cardinality of the fixed kernel of the component projection under the $n$th power of geometric Frobenius. This kernel is finite and contains the identity, so `neutralOrder_pos` gives strict positivity.

For finite twist groupoids, `stableDegreeMass_eq` computes the degree product with trivial character as

$$
 \#G^0(E)\,\#\mathcal T(G_E,X_E),
$$

where $\#\mathcal T$ denotes the cardinality of the twist groupoid, with automorphism denominators. `stableCard_equivalence` gives the invariance of this count by pulling back the constant weight. An isomorphism of group schemes together with an equivariant isomorphism of spaces induces an equivalence `schemeTwistsOfIso` by the free quotient comparison with trivial kernel. Consequently `stableDegreeMass_eq_of_iso` permits replacing $\mathcal T(G_E,X_E)$ in this formula by the twist groupoid for such an isomorphic action over $E$. The factor $\#G^0(E)$ is still computed on the original group scheme.
