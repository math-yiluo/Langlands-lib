# Restricting a simultaneous evaluation to an open subscheme

In the proof of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 5.7.2, pp. 103–104, interpolation uses the full space of
sections. The marked parameters belong to the open where the section is
generically regular semisimple. `OpenBlockEvaluationStatement` isolates
the passage between these two parameter spaces and the identification
of individual evaluation points. It is a derived statement of scheme
theory and assumes the given simultaneous map is flat.

Let $j:U\to A$ be an open immersion over $B$, let $t:\operatorname{Spec} K\to B$
be a field point, and let $e$ be a flat map from $A_K$ to affine space
over $K$ with coordinates in $\mathrm{Fin}(n)\times J$. The restriction
$e_U$ along the base change of $j$ is flat, since open immersions are flat
and remain open immersions after base change.

Take a compatible extension point of $U$ over a field map
$\varphi:K\to\Omega$. Suppose its image in $A_K$ followed by $e$ is the
morphism from $\operatorname{Spec}\Omega$ given by the joint tuple
$(x_{i,r})_{i,r}$ with coefficients mapped by $\varphi$. For every $i$,
applying `blockProjection` to the image under $e_U$ gives the prime ideal
of $K[J]$ that is the kernel of evaluation at $(x_{i,r})_{r\in J}$ with
coefficients mapped by $\varphi$. Indeed, precomposition with the
polynomial renaming $r\mapsto(i,r)$ selects exactly those coordinates.
This concerns the image scheme point even when the kernel is nonmaximal.

For jets, use $J=I\times\mathrm{Fin}(N)$, where $I$ indexes the invariant
coordinates, and let $x_{i,(r,m)}$ be the coefficient of degree $m$ in
the power series for coordinate $r$ at the $i$-th marked point. The
kernel description then gives the individual truncated jet point required
by the incidence estimate.
