# Stable equisingular germs on individual semisimple fibres

The stable germ in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.2.4, p. 264 and III.4.4, p. 363, acts on
nearby stable equisingular distributions. Detecting its image is part of
the comparison in Arthur, *A stable trace formula III*, §3, pp. 34–35.
`StableGermFibreTestingStatement` is a derived localization criterion for
this domain over nonarchimedean local fields of characteristic zero.

Fix a source Levi, a semisimple centre `D` and stable orbital rows `m`.
Write $H_a$ for `stableFibreAt D m a`, the subspace of the local dual at
parameter $a$ annihilating the kernel of all stable rows. For any parameter
set $U$, the stable part of `supportedOn` over $U$ is the sum of the
$H_a$ for $a\in U$. The sum is algebraic. The point is that the summands
can be chosen stable individually even when stability is only known for
the sum.

Let $E$ be `equisingularValues L D`, the parameters attained on rational
equisingular semisimple classes, and let $Z$ be a submodule of the
invariant distribution space. If $H_a\le Z$ for all $a\in E$ in a
neighbourhood of `D.c`, then all sufficiently near stable equisingular
distributions belong to $Z$. This implication has no hypothesis about
separating the rational classes within a stable fibre.

For the converse assume `RationalGermCuts L D` and `OrbitRepresentatives`
for the semisimple fibre at each $a\in E$. The former gives a finite
partition on that fibre by invariant clopen cuts over rational
equisingular classes. The latter includes finiteness of representatives
of the relevant unipotent orbits. Then $H_a$ is exactly `stableSourceOver`
on the fibre for $a\in E$, and the full stable equisingular submodule is
$\sum_{a\in E} H_a$. In particular the preceding test becomes an
equivalence. The neighbourhood must work for every element of each
admitted fibre. No geometric existence of cuts or representatives is
asserted here.
