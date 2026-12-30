# Comparing integral subgroups over the completed disc

`Langlands.Ngo.Counting.CompletedNeutralIndexStatement` is the integral
point calculation for Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§8.5.8–9, pp. 159–160. The application uses the neutral models of the
ambient and endoscopic centralizers and the matching isomorphism. The
calculation works for a homomorphism $f:J\to K$ of commutative generic
groups with $J$ affine and integral models $M,N$ respectively. Assume
that $M$ is smooth with geometrically connected fibres.

Write $L$ for the completion of the maximal unramified extension of $F$.
`completedTransport` is the inverse image $T'$ of $N(\mathcal O_L)$
under $f_L$. Put $S'=M(\mathcal O_L)$, and write $S,T$ for the corresponding
subgroups of $J(F)$. Equality $S'=T'$ implies $S=T$.

For a lift of geometric Frobenius preserving and reflecting integrality,
`HasTorusQuotient` asserts $S'\le T'$ and supplies a `TorusCoordinate`
on the image of $T'$ in $J(L)/S'$, using the projection modulo that
image. The finite field $k$ specifies the power in the Frobenius law
of this coordinate. In the intended application it is the residue field
at the place. Then $S\le T$ and $[T:S]$ is $\#k-1$ in the split case
and $\#k+1$ otherwise. The statement includes the resulting formula
for $[T:Z]$ for every subgroup $Z\le S$, with relative index zero
at infinite index.

The geometric equality or the one-dimensional coordinate must be
established separately. The comparison uses Lang descent on the
smaller integral subgroup. It concerns neutral models independently
of the groups acting on the full affine Springer fibres.
