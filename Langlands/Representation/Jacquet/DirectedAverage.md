# Detecting Jacquet relations by averaging

For a subgroup $U$ of a topological group $G$, `IsAveragingCover k U K`
requires a directed cover by subgroups $K_i$ compact in $G$, each of
invertible pro-order over the field $k$ in its subspace topology. The
index type needs no order. All comparisons are by subgroup inclusion.
For a smooth representation $\rho$ of $G$ on a $k$-vector space $V$,
write $q_U$ for `Jacquet.mk ρ U` and $e_A$ for `Compact.normalizedAverage`
over an eligible compact subgroup $A$.

`mk_eq_zero_iff_exists_normalizedAverage` gives
$$q_U(v)=0 \quad\Longleftrightarrow\quad \exists i,\ e_{K_i}(v)=0.$$
`forall_mk_eq_zero_iff_exists_normalizedAverage` allows one index for a
finite set of vectors. By `normalizedAverage_eq_zero_of_le` vanishing
persists for every larger eligible compact subgroup. Consequently
`forall_mk_eq_zero_iff_eventually_normalizedAverage` also gives the
criterion with every member above a single bound. This includes the
empty set, since the cover contains a member covering the identity.

## Proof

When $A\le U$, the map $q_U$ is constant on each $A$-orbit. Applying
`Compact.map_normalizedAverage_const` gives $q_U(e_A v)=q_U(v)$ in
`mk_normalizedAverage_of_le`. For one compact subgroup the equivalence
$e_A v=0 \iff q_A(v)=0$ is `Compact.normalizedAverage_eq_zero_iff`, from
the isomorphism between fixed vectors and coinvariants. Monotonicity of
the relation spans now gives persistence. Substituting the equivalence
at each index in the directed union criteria of `DirectedCoinvariants`
proves both existence statements. For the final criterion apply persistence
in one direction and take the bound itself in the other.

## Source and scope

Vignéras, *Représentations ℓ-modulaires d'un groupe réductif p-adique avec
ℓ ≠ p* (1996), I.4.10(a), printed p. 34 (PDF p. 52,
`provided-74667a7cddb3bdafff85f01c658605ce7d929f6da73950d79457c46bcd761dd4`,
SHA-256 `4d2daeee16515f994dfb04157915179b55b30d5bf2f874a16f13e7cb6fa7d657`),
uses an increasing sequence of compact open subgroups of invertible
pro-order. The directed family, simultaneous finite-set assertion and
persistence here follow from the span and orbit arguments above. The
proof needs neither openness of the members in $G$ nor normality in $U$.
