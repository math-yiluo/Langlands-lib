# Central approximation outside a sufficiently large finite set

Consider the outside levels in Arthur, *A stable trace formula II. Global
descent formulas*, §1, pp. 11–13, (1.4) and (1.5). For a central morphism
$i:Z\to G$ over a number field $F$ and a family $z_v\in Z(F_v)$,
`RationalOutside` means that some $a\in Z(F)$ satisfies
$$
i(a_v)i(z_v)^{-1}\in K_v\qquad(v\notin S).
$$
`TrivialOutsideClasses` requires this for every family equal to $1$ at
all but finitely many places. This property persists on enlarging $S$.

Assume the [finite class set statement](InducedClassNumber.md) and let
$Z$ be induced. Then `eventually_trivialOutsideClasses` gives one finite
threshold for $S$ depending only on $Z$. Above this threshold assume
$S$ contains the infinite places. The conclusion holds simultaneously
for all affine $G$, central $i$ and [hyperspecial levels](Hyperspecial.md)
outside $S$.

Indeed the union of the supports of the finitely many representatives
is finite. Include it in $S$. For a given $z$, the class set assertion
then supplies $a$ with $a_vz_v^{-1}$ lying in a compact subgroup of
$Z(F_v)$ at every remaining place. The continuous map induced by $i$
takes this subgroup to a compact subgroup of $G(F_v)$. Its elements
are central, so they lie in $K_v$ by [maximal compactness](CentralUnits.md).
