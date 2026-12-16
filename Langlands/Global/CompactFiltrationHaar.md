# Haar measure under a strictly contracting perturbation

`IsFiltrationPerturbation J I f` records the hypotheses on $f$ in
`IsSeparatedCompactFiltration.bijOn_add`. The additive subgroup $I$ contains
$J_0$, the ambient function $f$ is continuous and carries $I$ into $J_0$,
and differences in $J_n$ between points of $I$ give differences in $J_{n+1}$
between their images. For a separated compact filtration the map
$T(x)=x+f(x)$ permutes $I$.

`measurePreserving` shows that this permutation preserves additive Haar
measure restricted to $I$ when $I$ is compact and the Hausdorff topological
abelian group is second countable with its Borel measurable space. The
filtration terms can have empty interior, as happens for corrections
supported at a finite set of places inside a finite adelic lattice.

The proof derives the measure assertion from Haar invariance by averaging.
For every nonnegative measurable test invariant by $J_n$, composition
with $T$ preserves its integral over $I$. At $n=0$ this follows pointwise.
For a test $g$ invariant by $J_{n+1}$, average $g(T(x+z))$ over $z\in J_n$
with Haar probability. The precision gain gives $g(T(x+z))=g(T(x)+z)$.
The resulting average is the composition with $T$ of a $J_n$-invariant
test. Induction, Tonelli and translation invariance on $I$ give the claim.

For a closed set $S$ the closed sets $S+J_n$ decrease to $S$. Indeed,
for $x$ in all of them, the nested nonempty compact sets of $z\in J_n$
with $x-z\in S$ have a common element, necessarily zero. Applying the test
identity to their corresponding thickenings of $S$ and using continuity
of finite measures from above gives equality on closed sets and hence on
all Borel sets.
