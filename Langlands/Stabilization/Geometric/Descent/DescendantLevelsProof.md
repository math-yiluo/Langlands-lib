# Hyperspecial descendant levels outside the specified places

`descendantLevelsStatement` proves `DescendantLevelsStatement`, the local
conclusions following (1.5) in James Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 12–13. The proof applies
`descendantLevelsStatement_of_local` to `weylIntegrality` and
`localDescendantLevels`.

Write $q:G\to Q$ for the central induced torus quotient and
$j:H\hookrightarrow G$ for the inclusion of $q^{-1}(C_Q(x)^\circ)$.
Admissibility puts all infinite places in $S$. At each finite place
$v\notin S$, choose a reductive model with integral points $K_v$.
The hypothesis on $g$ gives $q(g_v)xq(g_v)^{-1}\in q(K_v)$.
By `weylIntegrality` every coefficient of the generalized Weyl polynomial
of $x$ is then integral in $F_v$. The reduction converts these local
conditions into `IntegralOutside`. Now `admissible_singleton_iff` gives
`UnitOutside` for the Weyl discriminant, the lowest nonzero coefficient.

With this unit condition in $F_v$ and the semisimplicity of $x$,
`localDescendantLevels` supplies a reductive model of $H$ over the local
integers whose integral points are precisely
$$
\{u\in H(F_v)\mid g_v j(u)g_v^{-1}\in K_v\}.
$$
This proves hyperspeciality outside $S$. The same local theorem applied
to a second admissible conjugator gives $g'_v=k g_v j(a)$ with
$k\in K_v$ and $a\in H(F_v)$. This is `FactorsAt`, which gives conjugacy
of the two levels by `FactorsAt.conjugate`. The factor $a$ may depend on $v$.
