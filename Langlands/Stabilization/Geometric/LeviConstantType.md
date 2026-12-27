# Finite compact type of the normalized Levi constant term

In the induction of Arthur, *A stable trace formula I*, §1, (1.7), used
in §2, pp. 30–34, the restriction to a Levi must respect the Hecke
condition at infinity. `LeviConstantTypeStatement` concerns the actual
normalized integral `Integration.value` of `LeviParabolicFactors` on a
specified source component. It assumes `LeviConstantSupportStatement`
and uses the radical cells statement for the parabolic decomposition.

Write $e$ for the inclusion of the source component, $S$ and $H$ for
the source and target archimedean compact groups there, and $K$ for
the compact group in the integral. `Integration.CompatibleAt` asks that
$e(S)\subseteq H$ and that each $k\in K$ have the form $db$ with
$b\in H$ and $d$ centralizing $e(S)$. For a product with archimedean
part in $H$, the finite part provides such a $d$ when the source compact
maps into $H$.

Suppose the target test is smooth, compactly supported modulo the center
and of finite two-sided compact type. For the resulting integral $F$,
`ArchCompact.FiniteTypeAt` says that the functions
$$
(s,t)\longmapsto F(sat),\qquad (s,t)\in S\times S,
$$
for all $a$ in this source component lie in one finite-dimensional
complex vector space. This is the component condition from
`ArchCompact.FiniteType` in `HeckeTests`.

The reason for the compatibility hypothesis is that, after conjugating
the radical variable by $e(t)$, the compact variables act by translation
on the finite-dimensional span of the translates of the target test.
The factor $d$ can be absorbed into the evaluation point. Integration
preserves finite rank, and the modulus contributes scalar factors.
