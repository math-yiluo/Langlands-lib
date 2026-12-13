# Lifting a Levi endomorphism

For the negative chamber embedding see J.-P. Labesse, *Fonctions
élémentaires et lemme fondamental pour le changement de base stable*,
Duke Math. J. 61 (1990), §4, Proposition 6, pp. 523–524. The argument
below isolates an elementary construction for the case of a parameter on
a wall. It uses `BorelEmbedding` and `UnipotentDecomposition` from
`PrincipalSeriesLeviRestriction` and the direct summand predicate from
`PrincipalSeriesSphericalSummand`.

Write $r$ for restriction to the Levi $L$, with the inducing character
adjusted by the ratio of the two half moduli. For an intertwining
endomorphism $p$ of the resulting principal series of $L$, set
$$
 (P f)(g) = (p(r(\pi(g)f)))(1).
$$
The formula for $P$ inherits the open stabilizer of $f$. An upper
unipotent element factors into a Levi unipotent and an element all of
whose Levi conjugates are upper unipotent. The latter disappears upon
restriction, and the former disappears upon evaluation at $1$ after
applying $p$. Torus covariance follows by cancelling the Levi half
modulus in the character ratio. Right translation intertwines directly,
and restriction gives $rP=pr$.

When the Levi spherical span is an irreducible direct summand, take $p$
to be the projection onto it. Every ambient fixed vector restricts to a
Levi fixed vector, so its restriction is unchanged by $p$. Equality of
ambient fixed vectors follows by evaluation at the identity under the
Iwasawa hypothesis. Finally, any nonzero subrepresentation whose
restriction lies in the Levi span maps onto that span. Some translate has
nonzero evaluation at the identity, and the restriction map intertwines
the Levi action with an irreducible target.
