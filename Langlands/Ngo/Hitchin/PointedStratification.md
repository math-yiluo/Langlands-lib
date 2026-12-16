# Finite radicial maps over the pointed strata

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), p. 94, §5.3, forms the space of normalizations over the
pointed base and stratifies that base in (5.3.3).

`Langlands.Ngo.Hitchin.PointedStratificationStatement` uses the curve,
parameter and toral map hypotheses of `CameralNormalizationStatement`.
In particular $X$ is a smooth projective geometrically connected curve
over a field, the parameter scheme is of finite type over that field,
and the finite flat surjective toral morphism is invariant under the
finite étale group action and étale over the regular open. Let $U$ be
the generically regular open and $P$ the space `pointedBase` of lifts of
the mark over the parameters regular at the mark. For any universal
family of simultaneous equivariant normalizations over $N\to U$, the
construction `pointedNormalization` is
$$
f:N\times_U P\longrightarrow P
$$
using `forgetToRegular` for the map $P\to U$.

The assertion is that $f$ is separated of finite type and bijective on
geometric points, and that `HasNormalizationStrata` holds. This means
there is a finite partially ordered stratification by integral locally
closed subschemes of $P$. The closure of each stratum is the union of
the strata with smaller or equal label. On each stratum the pullback
of $f$ is finite, surjective and radicial, and induces a homeomorphism.
Its source is irreducible and maps into a single connected component
of $N\times_U P$. If $P$ is irreducible, a unique greatest label occurs
and its stratum is open dense.

The geometric point bijection and existence of such a stratification
are also asserted for the pullback along any map to $P$ from a
Noetherian scheme. This includes the pointed space over an algebraic
closure of the ground field. The stratification can be chosen afresh
after base change, since irreducibility can change on extending the
field. The irreducibility hypothesis for the greatest label is explicit.
Lemma 5.3.2 supplies the geometric irreducibility in the Hitchin
application under the degree bound $\deg D>2g$.

The reduction to `RadicialStratificationStatement` uses uniqueness of
the universal family up to cartesian isomorphism and invariance of the
geometric point bijection under pullback. On the resulting strata the
finite radicial surjections are closed bijections of spaces, accounting
for the connected component assertion.
