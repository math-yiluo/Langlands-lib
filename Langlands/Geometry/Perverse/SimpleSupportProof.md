# Support by the open set criterion

`simpleSupport` proves [`SimpleSupportStatement`](SimpleSupport.md) for
$X$ of finite type over a finite field or its algebraic closure, with
$\ell$ invertible. The argument uses the boundary characterization in
`OpenIntermediate` directly, without classifying simple objects by their
generic local systems.

Let $S$ be the locus of nonzero ordinary geometric stalks of a perverse
sheaf $K$. Restriction to an open $W$ is nonzero exactly when $S$ meets
$W$, by [`nonzeroLocus_meets_iff`](NonzeroLocus.md).
The extension by zero $E$ of $K|_W$ has nonzero locus contained in
$S\cap W$. On $W$ this follows from the invertible adjunction unit.
On the reduced closed complement it follows from the vanishing of the
pullback of extension by zero along a disjoint immersion.

Suppose $K$ satisfies `NoBoundary` for $j:U\hookrightarrow X$. For a
complex $E$ in middle degrees at most zero with $j^*E=0$, put
$P={}^p\tau_{\geq 0}E$. This belongs to the heart and $j^*P=0$.
Indeed a map from $j^*P$ to itself corresponds to a map from $P$ to
$Rj_*j^*P$, which is in middle degrees at least zero. By the universal
property of truncation this map is determined by its composite with
$E\to P$, and the latter vanishes by adjunction. Thus the identity of
$j^*P$ vanishes. Every map $E\to K$ factors through $P$, so it vanishes
by the boundary condition.

Apply this to the extension by zero above, which is in middle degrees at
most zero by `le_extendByZero`. If $S$ meets $W$, then $K|_W$ is nonzero.
By adjunction its identity and zero endomorphism correspond to distinct
maps $E\to K$. Hence $j^*E$ cannot vanish, so $S$ meets $W\cap j(U)$.
Every open neighbourhood of every point of $S$ thus meets $S\cap j(U)$.
Taking closures and using $S\cap j(U)\subseteq S$ gives
$$
\overline S = \overline{S\cap j(U)}.
$$

For a simple $K$, the locus $S$ is nonempty by geometric detection. Every
open meeting $S$ gives nonzero restriction and hence `NoBoundary` by the
simplicity criterion in `IsIntermediateExtension`. The preceding argument
now says any two opens meeting $S$ have intersection meeting $S$. Thus
$S$ is irreducible, and so is its closure.
