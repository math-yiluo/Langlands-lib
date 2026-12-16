# Étale quotients of a constant abelian group

This is the sheaf construction underlying Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§5.5.2–4 (pp. 98–99). The application has two
systems of relations on the cocharacter lattice, one for each centralizer
model. Here the constant group $M$ can be any abelian group.

## From a single representative to local representatives

Fix a scheme $X$ and a subgroup $N_x\le M$ at each scheme point.
For $f:U\to X$ in the small étale site define
$$
  N(U)=\bigcap_{u\in U}N_{f(u)},\qquad Q_0(U)=M/N(U).
$$
`common` is this intersection. `common_le` gives the inclusion
$N(U)\subseteq N(V)$ along every arrow $V\to U$ over $X$. Thus the
identity on representatives induces `transition`, going from $Q_0(U)$
to $Q_0(V)$. These are the restriction maps of `presheaf`.

When the relations grow with a stratum label and the labels met by $U$
have a least element, $N(U)$ is the relation subgroup at this least label.
This recovers the local quotients and transitions of §5.5.2. A class in
$Q_0(U)$ is represented by one element of $M$ on all of $U$. For example,
on two disjoint copies of the same object these classes give only the
diagonal in the product of the two quotients. The definition `sheaf`
therefore takes the associated étale sheaf $Q$ of $Q_0$. `projection`
is induced by the pointwise projection from the constant presheaf.

## Geometric stalks and recognition

`OpenRelations` means that for each $m\in M$ the set of points where
$m\in N_x$ is open. `EtaleRelationQuotientStatement` says that, under this
condition, the projection $\underline M\to Q$ is an epimorphism with
stalks presented by the maps $M\to M/N_x$. More precisely, `germ`
takes the germ of a constant representative on any pointed étale
neighbourhood, using `Scheme.pointSmallEtale`. `Presents` requires this
map to be surjective with kernel $N_x$ at every geometric point over $x$.

Indeed every germ before sheafification has a representative in $M$.
Such a representative dies exactly when the relation holds throughout
some pointed étale neighbourhood. This is equivalent to membership in
$N_x$ by openness. Sheafification preserves the geometric stalks.

For every other sheaf $F$ **with a map** $\underline M\to F$ satisfying
the same germ condition, the statement gives an epimorphism and a unique
isomorphism $Q\simeq F$ compatible with the two maps. The comparison can
be formed by sending each single representative to its given section
in $F$. All common relations vanish there by the geometric stalk test,
so the map descends and extends by sheafification. It is an isomorphism
on every geometric stalk. Finally, enlarging the subgroups pointwise to
another system of open relations gives a unique compatible epimorphism
of quotient sheaves. This specifies its action on every local
representative.
