# Restriction of the positive roots and character factors

Keep the Cartans and root triple of `CayleyLeviRoots`, with compact
normal $N$ in the inverse Cayley Cartan $\mathfrak t$. For a compact
Cartan with positive roots $V$, `normalizedCompactCharacterTerm` denotes
the expression

$$
 e^{(\lambda-\rho_V)(y)}
 \prod_{\delta\in V}\frac{|1-e^{-\delta(y)}|}{1-e^{-\delta(y)}}.
$$

The expression is defined algebraically for every logarithm, using Lean's
division convention. It describes a single factor before summing over
Weyl indices.

`corootGenerator_inverseCayleyRoot` identifies the compact coroot generator
of the transformed root with $N$. The root evaluates to $2i$ on both
vectors. Their difference lies in the common tangent. The generator is
trace-orthogonal to that tangent by its defining duality, and $N$ is
trace-orthogonal by the root triple calculation. Thus the difference has
zero trace square and vanishes by negative definiteness on compact vectors.

Let $\{\beta\}\cup S$ be a positive system with compact coroot generator
of $\beta$ equal to $N$. `wallLeviPositiveRoots` is the image of
`wallOrthogonalRoots` under `wallLeviForm`. The orthogonal roots are
exactly the positive roots vanishing on $N$. Projecting a regular chamber
vector along $N$ therefore preserves the values of these roots. By
`wallLeviForm_bijOn`, the projected vector in the Levi Cartan is regular
and defines exactly the image system. This proves
`wallLeviPositiveRoots_isPositiveSystem`.

The restriction map is injective on the orthogonal roots. Reindexing the
sum defining $\rho$ and the product in the displayed expression proves
`wallLeviForm_rho` and `wallKernelTerm_eq_levi`. In particular the latter
identifies `wallKernelTerm` at a common tangent vector with the displayed
expression on the Levi Cartan for the restricted parameter.
