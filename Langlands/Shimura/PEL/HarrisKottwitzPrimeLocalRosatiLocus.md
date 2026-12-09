# The Rosati locus of a localized integer-order action

The involution condition in Kottwitz's moduli problem (§5) is a closed
condition on endomorphisms of a polarized abelian scheme. For an action of the
prime-local order obtained from an actual integer-order action,
`rosatiCompatible_localizedIntegerOrderAction_iff` expresses that condition by
equalities of actual homomorphisms to the dual abelian scheme.

The proof uses the injectivity of the map from actual homomorphisms to their
prime-to-\(p\) localization. Equality in the localization gives an integer
denominator that annihilates the difference. Multiplication by its positive
absolute value is injective on abelian-scheme homomorphisms over any base.
On the integer order, the two Rosati expressions are the localizations of
the corresponding actual compositions. Since both expressions are
linear over \(\mathbb Z_{(p)}\), compatibility on the integer order implies
compatibility on the localized order.

An equivariant actual isomorphism carrying the homomorphism to the dual
preserves localized Rosati compatibility. Contravariance of the dual
intertwines the two dual actions and reduces each equation to cancellation
of isomorphisms on the source and target.

`primeLocalRosatiLocus` uses `relativeRosatiLocus` to impose the actual
equalities on an integer basis. It is a closed immersion over the base.
For every scheme over that base, a lift exists exactly when the pullback of
the localized action satisfies the Rosati equation for the pullback dual
witness and homomorphism to the dual. This comparison uses the base-change
formula for the localized integer-order action.

Reference. R. E. Kottwitz, *Points on Some Shimura Varieties over Finite
Fields*, J. Amer. Math. Soc. **5** (1992), §5, pp. 389–392.
