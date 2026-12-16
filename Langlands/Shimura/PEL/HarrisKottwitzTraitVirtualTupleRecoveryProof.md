# Recovering geometric fixed points by representability at tame level

`IntegralRepresentation.traitVirtualTupleRecovery` proves the two parts of
`TraitVirtualTupleRecoveryStatement`. Both parts are also available as
theorems with explicit arguments in the same namespace.

## Constructing the point

`exists_traitVirtualTuple_iso v RW RU a b m hU Y e` starts with the
level-\(W\) tuple \(Y\) and an isomorphism \(e : \varphi^* Y_b \to Y_a\),
where subscripts denote translation and \(\varphi\) is
`traitGeometricFrobenius v m`. Write \(S\) for `traitGeometricBase v`.

For each connected component \(c\) with inclusion \(k_c\), take the
isomorphism class of \(k_c^*Y\). The inverse of `RW.represents` sends
this family to a morphism \(y : S \to\) `RW.scheme`. This construction,
`exists_represented_hom`, works on any prime-local test scheme.

Now \(S\) is connected. On its sole component, write \(k=k_c\) and let
\(\varphi_c\) be the restriction of \(\varphi\). The identity
\(k\circ\varphi_c=\varphi\circ k\) and the pullback comparisons give
\[
 \varphi_c^*((k^*Y)_b) \simeq k^*(\varphi^*Y_b)
   \xrightarrow{k^*e} k^*Y_a \simeq (k^*Y)_a.
\]
Smallness of \(U\) makes this isomorphism unique. The reverse direction of
`levelMap_eq_precomp_iff_existsUnique_iso` therefore gives the equality
\(a_*\circ y=b_*\circ y\circ\varphi\) of the represented legs. Applying the
inverse of `traitFixedPointHomEquiv` gives a geometric fixed point \(z\)
whose associated morphism is \(y\).

Let \(T_z\) denote the representative of `traitVirtualTuple` and \(u_z\)
its `virtualIso`. By `FixedTuple.represents`, the classes of \(k^*T_z\)
and \(k^*Y\) agree. In `iso_of_represents` the inclusion \(k\) is lifted to
an isomorphism over the prime-local base using `componentInclusionIso`.
Pulling this class equality back along its inverse and using the composition
and identity laws of `connectedClassTowerPullback` yields equality of the
classes on \(S\). `Quotient.exact` gives an isomorphism \(i : T_z \to Y\)
at level \(W\). Both \(i_a\circ u_z\) and \(e\circ\varphi^*(i_b)\) are
isomorphisms from \(\varphi^*((T_z)_b)\) to \(Y_a\) at level \(U\).
`WithAwayLevel.Iso.eq_of_small` identifies them.

## Uniqueness

`eq_of_traitVirtualTuple_iso v RW RU a b m hU z z' i` takes any
level-\(W\) isomorphism \(i : T_z \to T_{z'}\). Pull it back along each
component inclusion and use `Quotient.sound` to identify the two classes.
By `FixedTuple.represents`, the represented families coincide pointwise.
Injectivity of the representing equivalence gives equality of the
underlying morphisms. Subtype extensionality and injectivity of
`traitFixedPointHomEquiv` then give \(z=z'\).
