# The paired action on selected connected inductions

`Langlands.Endoscopy.Tempered.SelectedActionStatement` states a local
comparison for the ordinary component in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*, Appendix D.2,
pp. 181–182. This is a derived form of the passage from the full inducing
classes to the connected calculation in D.2.2. It retains the actual
operators needed in the generic-action argument of D.2.1.

Let `P` be a `TablePlace` and $H$ its identity subgroup. Assume that $H$
is locally compact and nonarchimedean and that compact open subgroups of
the full Levi are cofinal among open subgroups. Let $(Y_d,T_d)$ be a
family of representations of $H$ with equivariant endomorphisms, equipped
with `FiniteLocal.Selection P Y T`. The selection includes the local
normalized integral and pairing data. It allows either a parabolic meeting
every component or the two-coset geometry with parabolic contained in $H$.
In both cases the comparison of a pair may use the conjugation `P.c`.

For every $d$ there is a residual occurrence $b$ with $H$-intertwiners

$$
Y_d \xrightarrow{\iota} I_b|_H \xrightarrow{\pi} Y_d,
\qquad \pi\iota=1,\qquad R_b\iota=\iota T_d.
$$

Here $I_b$ is the full induction and $R_b$ is `P.R.selfMap` for the
given word at the support class of $b$. The projection is a left inverse
as a representation map. Only the inclusion is required to respect the
specified endomorphisms. The occurrence can depend on $d$.

Suppose the full Whittaker datum $(N,\eta)$ and the connected one
$(U,\chi)$ are identified by a group isomorphism $U\simeq N$ preserving
both the elements in the ambient group and the characters. If every
$(N,\eta)$-functional on each full induction is fixed by its self-map,
then every $(U,\chi)$-functional on $Y_d$ is fixed by $T_d$. Moreover,
`FixesGeneric T Δ U χ` holds for every indicated family of irreducible
splittings. The full functional hypothesis is the ordinary conclusion of
`SignedTableActionStatement`. The selected conclusion applies to the
`fixedInduction` family in `ConnectedRemovalStatement`. No count of
Whittaker lines or uniqueness of a selected class is assumed in this
passage. The extraction of the common scalar from matched tests is a
separate assertion.
