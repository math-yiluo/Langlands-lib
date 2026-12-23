# Exchanged pairs of support spaces in a Jacquet filtration

The component trace argument in the setting of AGIKMS, Appendix B, uses a
single filtration step for a pair of exchanged cells. The following internal
lemmas explain why an exchange on support spaces survives two quotients.

Let $T$ preserve a filtration by invariant subspaces. `supportImage` takes
the intersection of a given subspace with the upper step and maps it to
the successive quotient. Suppose the sum of two invariant spaces $S,U$
is that upper step and their intersection is the lower step. Suppose also
that $T(S)\subseteq U$ and $T(U)\subseteq S$. Then `Exchanged.of_step`
gives an equivariant projection $e$ on the grade with $eT=T(1-e)$. Indeed,
the two images span by the sum condition. If representatives from the two
spaces have equal images, their difference lies in the lower step, so both
lie there. Thus the images are complementary. `Exchanged.of_compl` proves
the projection identity by writing each vector as a sum of its components.

For a smooth complex representation $\rho$ of a topological group and a
subgroup $N$ in which compact sets lie in compact subgroups, `jacquet_map_inf`
shows that the coinvariant quotient $q$ satisfies
$q(S\cap U)=q(S)\cap q(U)$ for $N$-stable subspaces. If $q(a)=q(b)$ with
$a\in S$ and $b\in U$, their difference is already a relation for a compact
subgroup of $N$. Its averaging projector therefore gives the same average
on $a$ and $b$. The finite orbit formula puts the common value in both
spaces. The projector is idempotent, so its value on $a$ differs from $a$
by a vector in its kernel, hence by a relation for $N$. This supplies the
common representative. Sums are preserved by any linear image.
