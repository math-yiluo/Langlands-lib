# Rational components at a set of places

Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 12–14 and §2, (2.8), uses a global quotient of rational points in the invariant denominator and local components in the Jordan decomposition. For a number field $F$, a component of $Q$ and a rational point $s$ on it, write $C$ for the full centralizer of $s$. The homomorphism `rationalDiagonal` is
$$
 C(F)/C^\circ(F) \longrightarrow
 \prod_{v\in S} C_v(F_v)/C_v^\circ(F_v),
$$
where the centralizers on the right are taken in the chosen local components. For central descent, $Q$ is the central quotient. The construction works for arbitrary $s$.

`centralizerDiagonal` localizes a representative by the centralizer comparison isomorphism at each place. Its compatibility with inclusion follows by evaluating the factorization of this isomorphism on the extended point. `stableDiagonal_projection` applies compatibility of the component scheme quotient with extension of points. In particular the stable diagonal of any globally represented component lies in the image of `localComponentMap`. Its unique preimage defines `rationalDiagonal`. Injectivity of `localComponentMap` gives the homomorphism laws and the formula `rationalDiagonal_projection` on representatives.

If $S$ is nonempty, `rationalDiagonal_injective` follows from injectivity of the stable diagonal and the global component comparison. `rationalDiagonalAt` transports the homomorphism to a specified tuple equal to the localization of $s$, retaining injectivity for nonempty $S$ and compatibility with `stableDiagonalAt`. No surjectivity at the local places is assumed.
