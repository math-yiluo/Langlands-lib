# Generating stable equisingular germs by descent

`StableSliceGenerationStatement` gives a criterion for extending an
identity on descended distributions to an assertion on a whole germ
filter. It is derived for the stable descent argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.4.3–4, pp. 362–363, and the stable germ comparison in Arthur,
*A stable trace formula III*, §3, pp. 34–35. The field is nonarchimedean
of characteristic zero. The Levi and its connected centralizer are
represented by `M` and `R`, with semisimple centres `D` and `A`.

Let $c$ be a map of invariant test quotients satisfying the regular
stable descent equations on a slice $P$. `P.CoversAt a B` requires that,
for every neighbourhood of $B$ in the centralizer parameter space, all
sufficiently near regular stable rows at $a$ are nonzero scalar multiples
of ambient rows reached by the slice in that neighbourhood. Given this
condition for a finite $B$, every member of `stableFibreAt D m a` is an
image under $c^*$ of a stable distribution supported over $B$ in the
sense of `supportedOn`.

Write $H$ for the stable equisingular filter near `A.c` and $K$ for its
ambient counterpart near `D.c`. `P.CoversNear L N` requires that for
each neighbourhood $U$ of `A.c`, every sufficiently near allowed $a$
admits such a finite $B$ inside the allowed centralizer parameters in
$U$. The neighbourhood of $a$ used to cover regular rows can depend on
$a$, $B$ and the chosen neighbourhood of $B$.

Assume this coverage, rational cuts and orbit representatives on the
allowed centralizer fibres. Then $K\le\operatorname{map}(c^*)H$.
Consequently every property holding eventually on these images holds
eventually on $K$. In particular stable support on the images gives
`StableGermValues` for a linear germ representative and stable inputs
with the stipulated Levi rows. If $c^*$ also preserves equisingular
support near the origin, the two filters coincide.

For the input slice in `NoncentralStableGermDescent` the last implication
allows one to use its support conclusion on the entire ambient domain.
The geometric coverage, rational cuts, orbit representatives and the
hypotheses of that descent calculation remain separate inputs.
