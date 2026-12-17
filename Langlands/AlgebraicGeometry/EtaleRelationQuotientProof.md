# Geometric presentations of étale quotient sheaves

`Langlands.AlgebraicGeometry.etaleRelationQuotient` proves
`EtaleRelationQuotientStatement` from
[`EtaleRelationQuotient`](EtaleRelationQuotient.md). The construction
abstracts the passage from a lattice with varying relations to a sheaf
in Ngô §§5.5.2–4. The proof uses filtered colimits for stalks and the
cokernel property of epimorphisms of abelian sheaves.

## Representatives in a geometric stalk

Write $Q_0$ for `presheaf N`. Fix a geometric point $s$ over $x$ and
a pointed étale neighbourhood $(U,t)$. The map
$$
M \longrightarrow M/N(U)=Q_0(U) \longrightarrow (Q_0)_s,
\qquad N(U)=\bigcap_{u\in U}N_{f_U(u)},
$$
is independent of $(U,t)$. Indeed, two neighbourhoods have a common
pointed refinement and the constant presheaf restricts by the identity
(`const_eq`). Naturality of `project` gives `quotient_eq`. Every element
of the filtered colimit comes from some neighbourhood. Lifting its class
there to $M$ and using independence proves `quotient_surjective` for
**every** choice of $(U,t)$.

`quotient_zero_iff` identifies the kernel. If the class of $m$ has zero
germ, `toPresheafFiber_eq_iff'` gives a pointed refinement $V\to U$
where its restriction is zero. Thus $m\in N(V)$, and evaluating at the
point of $V$ above $x$ gives $m\in N_x$. Conversely, if $m\in N_x$,
the locus $O=\{y\mid m\in N_y\}$ is open by hypothesis. The geometric
point lifts through $O\hookrightarrow X$ because its source has just one
point. On this pointed étale object $m$ belongs to the common subgroup,
so its germ vanishes. This is where openness enters the proof.

By naturality of the sheafification unit, `germ_projection` writes the
specified germ as the map above followed by the stalk map of
$Q_0\to Q_0^\#$, where $Q_0^\#$ is the associated sheaf. This last map
is an isomorphism. Hence `presents_projection` gives surjectivity and
kernel $N_x$ for the sheaf as well.

## Comparison by kernel inclusion

The geometric points obtained from algebraic closures of the residue
fields cover $X$. By `Scheme.isConservative_pointSmallEtale` and joint
faithfulness for abelian groups, equality of sheaf maps can be checked
on these stalks. They all lie within the quantifiers of `Presents`.

For any $q\colon\underline M\to F$, `germ_eq` factors the specified
map as $M\to(\underline M)_s\xrightarrow{q_s} F_s$. The first arrow
is surjective by the same constant-presheaf calculation and invariance
of stalks under sheafification. If $q$ presents $N$, the composite is
surjective, so $q_s$ is surjective. Cancelling $q_s$ on each stalk proves
that $q$ is epic (`Presents.epi`).

Suppose $r\colon\underline M\to G$ presents $N'$ and $N\le N'$.
Write $k$ for the kernel inclusion of $q$. For a stalk element $a$ in
the source of $k_s$, lift $k_s(a)$ to $m\in M$. Since $q_s k_s(a)=0$,
we have $m\in N_x\subseteq N'_x$ and hence $r_s k_s(a)=0$. Joint
faithfulness gives $r k=0$. Now $q$ is the cokernel of $k$ in the
abelian category of sheaves. `Abelian.epiDesc` yields a map $f$ with
$fq=r$. It is epic because $r$ is epic, and unique because $q$ is epic.
This proves `Presents.factor`.

For equal relations, factor in both directions. Both composites are
identities by cancellation, giving `Presents.iso` and its uniqueness.
Applying these comparisons to the canonical projections proves both the
recognition and enlargement assertions.
