# Matching twisted factors under specialization

The fixed-cell identity in AGIKMS §4.3, pp. 84–86, motivates the following
algebraic specialization argument. One can use it when an equivalence away
from a special parameter has poles in either direction. The calculation starts
with the regular maps after clearing those poles.

A `Specialization` consists of a complex vector space of sections, an
injective endomorphism $t$ and a surjection onto the special fiber with kernel
equal to the image of $t$. A `Comparison` of two such spaces $A$ and $B$
supplies maps $f:A\to B$ and $g:B\to A$ commuting with the parameters and
satisfying $gf=t_A^d$ and $fg=t_B^d$ for some natural number $d$.

Write $F_i$ for the image in the first fiber of those $x$ satisfying
$f(x)=t_B^i y$ for some $y$. Define $H_j$ in the second fiber with $g$ in
place of $f$. The two chains decrease from the full fibers at zero to zero at
$d+1$. For instance, $f(x)=t_B^{d+1}y$ implies $x=t_A g(y)$ by cancellation.

For $i+j=d$, the condition $f(x)=t_B^i y$ is equivalent to $g(y)=t_A^j x$.
The pairs of specializations of such $(x,y)$ form a linear relation between
$F_i$ and $H_j$ surjecting onto both. If the first entry belongs to $F_{i+1}$,
choose $x'$ with the same specialization and $f(x')=t_B^{i+1}y'$. Then
$x-x'=t_A z$, and
$$
 g(y-t_B y')=t_A^j (x-x')=t_A^{j+1}z.
$$
Thus the second entry belongs to $H_{j+1}$. Interchanging the maps gives the
converse.

`Comparison.Lifts` requires lifts of two fiber operators which commute with
the parameters and intertwine through $f$. Cancellation gives the reverse
intertwining through $g$. The defining relation is therefore stable under
these operators. Applying this argument to every group element and the two
twisting operators, `Comparison.common` matches the successive quotients using
`StableSeries.common_of_relations` with the reverse permutation on $d+1$
indices. The construction also covers $d=0$.
