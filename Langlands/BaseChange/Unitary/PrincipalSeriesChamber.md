# Antidominant embeddings of spherical irreducibles

`HasAntidominantEmbedding R V` means that $V$ embeds into normalized induction of some unramified character $\eta$ with $\mu_\eta(\alpha_i^\vee)\geq 0$ at every simple root. This is Labesse's negative chamber, since his parameter has the opposite sign. The result below provides the chamber representative needed to use the separation of Proposition 8 in the replacement argument of Proposition 9 (Labesse 1990, pp. 525–528).

`hasAntidominantEmbedding_of_labels` assumes that $V$ is irreducible, has a nonzero vector fixed by the level, embeds into the principal series of $\chi$, and has a finite set of Weyl labels for $\chi$. It requires a commutative torus, one-dimensional level-fixed spaces in all the principal series, the spherical $c$-function formula with representatives of every Weyl class, a strictly positive cocharacter $\tau$, and the singleton inversion set formula for each simple reflection.

## Moving an embedding

`isSubrepresentation_of_orbit_integral` takes an intertwiner $i$ to a principal series and a nonzero vector $v$ of $V$. Suppose the integral

$$
\int i(v)(r(x)g)\,d\nu(x)
$$

converges absolutely for every $g$ and equals a nonzero vector of another principal series as a function of $g$. By right translation the same formula gives a vector of that principal series on each translate of $v$. The orbit spans $V$ by irreducibility. Induction on the span, using additivity and scalar linearity of the integral, proves integrability and existence of a target vector for every input. Evaluation determines that vector uniquely. The resulting linear map commutes with right translation and is nonzero at $v$, hence injective.

For `isSubrepresentation_translate`, rescale a nonzero fixed vector so that its image is the normalized spherical vector. This uses the fixed line in the source principal series. In the convergence cone the spherical integral is the target spherical vector multiplied by the nonzero factor `RootData.c_ne_zero_inCone`. Applying the orbit argument gives an embedding for the translated character.

## Maximizing the parameter

By `isSubrepresentation_iff_exists_label` in `PrincipalSeriesInducingWeight`, every inducing parameter of $V$ is represented among the given finite labels. Choose one maximizing $\mu_\eta(\tau)$. If a simple pairing were negative, the corresponding rank-one parameter would have norm strictly below one. Since the simple reflection inverts only that root, the preceding transport applies. By the valuation action of the reflection, the new value is

$$
\mu_\eta(\tau)-\alpha_i(\tau)\mu_\eta(\alpha_i^\vee),
$$

strictly larger by positivity of $\tau$. Thus all simple pairings are nonnegative.
