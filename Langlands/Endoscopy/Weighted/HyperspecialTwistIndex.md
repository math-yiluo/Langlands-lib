# The surviving twist count for a reductive integral model

Let $G$ be connected reductive over a nonarchimedean local field $F$
of characteristic zero with reductive integral model $\mathcal G$
and `WaldspurgerGroupBound`. Use `HyperspecialTwistData` for an origin
$o$ preserving the model and a rational twisted point $\eta$ whose
action has finite order prime to the residue characteristic. Put
$N=G_\eta(F^{\rm sep})$ for the connected centralizer on geometric
points and $I=Z(G(F^{\rm sep}))^\eta N$.

Choose representatives $t_i$ of $G(F)\backslash Y_\eta/I$, where
$Y_\eta$ consists of the $y$ such that $\sigma(y)^{-1}y\in I$ for
all absolute Galois elements $\sigma$. An index $i$ survives exactly
when for some $g\in G(F)$,
$$
    (g t_i)\eta(g t_i)^{-1}\in\mathcal G(\mathcal O_F)o.
$$
`HyperspecialTwistIndexStatement` includes the equivalence of this test
with `twistSurvives` and the finiteness of the surviving index set.
If $h$ is its cardinality, the statement gives, for every surviving $i$,
$$
  [G(F)\cap t_i I t_i^{-1}:G(F)\cap t_i N t_i^{-1}]=h.
$$
Here each intersection is taken by inverse image under
`twistRationalMap`. The equality is conditional on survival, allowing
an empty surviving set.

For $G=M$ this supplies the numerator in the fiber formula of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–153, immediately before (2). The comparison is the combination
of the two counts in *L’endoscopie tordue n’est pas si tordue*,
manuscript §5.7 (ii)–(iii), pp. 66–68, applied at an integral conjugate.
Changing the base point by $g t_i$ identifies the original double
classes with the new ones. The rational factor $g$ conjugates both
subgroups in the index and therefore does not affect the result.
The count concerns $I$ and its connected subgroup. The additional
centralizer index for an individual matched element enters separately
when counting pairs $(y,X)$.
