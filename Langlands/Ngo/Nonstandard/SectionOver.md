# Restricting sections over a fixed base

Let $N$ be a condensed $\overline{\mathbf Q}_\ell$ module on the
pro-étale site of $B$, with underlying abelian sheaf $P$. Let
$t:T\to B$, $s:S\to B$, and $a:S\to T$ satisfy $t\circ a=s$.
`sectionOverΓ` is the map on global sections induced by the comparison
from $t^*P$ to the abelian sheaf underlying $t^*N$.

Suppose $z\in\Gamma(T,t^*P)$ maps to the underlying global section of
$w:\mathbf 1\to t^*N$. Then `sectionOverΓ_resOver` says that restriction
of $z$ along $a$ maps to the underlying section of the pullback of $w$
over $B$. The proof writes the comparison for a composite as the two
successive comparisons, using the composition isomorphisms for both
pullbacks. Naturality of global section restriction then reduces the
claim to [sectionΓ_pull and sectionΓ_comp](SectionRestriction.md).

For a lift $b:T\to V$ over a weakly étale neighbourhood $V\to B$,
`germ_resOver` identifies the restriction of the abelian germ along $b$
with the germ along $b\circ a$. Both are obtained from the germ along
the diagonal by functoriality of restriction.

These calculations compare two descriptions of the action on the
ordinary fibre used in the generic representation argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, proof of Proposition
7.7.4. They are derived here for pro-étale modules.
