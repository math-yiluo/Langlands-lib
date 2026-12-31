# Grouping closed-disc translations into an adelic homomorphism

Consider a frame diagram $F$ over a scheme, a group scheme $J$ there,
and a bijection from its puncture indices to pairs $(i,j)$ with $j$ one
of $n_i+1$ branches at place $i$. For each puncture take a homomorphism
from its sections of $J$ into the local group $T_i$, sending restrictions
from the disc into the level of a given Lang subgroup $S_i$.

`FrameDiagram.assemble` maps the restricted group of puncture sections to
the restricted product of the groups $T_i^{n_i+1}$ with cyclic Frobenius.
The components are the prescribed maps, reindexed by `Equiv.piCongrLeft`.
A tuple is integral outside the image in the place set of the finite set
of exceptional punctures. `atBranch_ext` detects equality after evaluation
at all punctures, so the homomorphism laws follow componentwise.

For `DiscBranchCharts` use an integral, topologically Noetherian,
separated smooth curve of relative dimension one over an algebraically
closed field, with coordinates and the ground field test. Take a parameter
$a$ in $C$, a $G$-space $V$ with invariant map $\chi:V\to C$, a Higgs
object at $a$ with closed-disc frames, an open in $V$, a commutative
$J$ over $C$ and a stabilizer evaluation. The chart family identifies the
closed points with branches of the given indexed orbits and gives local
charts for the levels and geometric tests.

`translateAdeles` assembles the chart translations of puncture sections
of $a^*J$ using `translateSection_level`. For $J$ locally of finite
presentation, `principalTranslation` precomposes this homomorphism with
`closedDiagram.principal`. The two application lemmas give their exact
components. Assume further that $J$ is flat and affine over $C$ and
$G$ is smooth affine over the curve. If the embedding of a centralizer
adele in the ambient restricted product equals `principalTranslation`
of a rational point, `matchesPrincipal_of_embed` proves `MatchesPrincipal`
for this pair. This follows by evaluating the equality at each closed
point and applying `ClosedDiscChart.represents_principal`.
