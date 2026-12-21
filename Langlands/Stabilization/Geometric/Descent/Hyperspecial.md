# Hyperspecial levels for geometric descent

James Arthur, *A stable trace formula II. Global descent formulas*
(`arthur-stable-trace-formula-II`, SHA-256
`1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`),
§1, pp. 12–13, uses hyperspecial maximal compact subgroups in (1.5).
His local reference is Robert Kottwitz, *Stable trace formula: elliptic
singular terms* (`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`),
§7, p. 385, especially the convention immediately before Proposition 7.1.

For a finite place $v$ of a number field $F$, `IsHyperspecial v K` uses
the integral model description of a hyperspecial subgroup. It requires a
reductive group scheme over $\mathcal O_v$ with specified generic fibre
isomorphism to $G_{F_v}$, whose integral sections have image exactly $K$.
The valuation ring is the canonical one of the actual finite completion.
The image uses `IntegralModel.coefficientIntegralPoints`, so $K$ lives on
the same $F_v$-points as the local components of adèles. This definition
uses no choice of apartment or building. `HyperspecialOutside S K` applies
the condition to every finite place outside $S$. Inclusion of the infinite
places in $S$ is a separate condition.

`IsHyperspecial.maximalCompact` deduces compactness and maximality among
compact subgroups in the point topology for affine $G$. The two fibres are
connected reductive by reductivity of the model. The proof applies
`IntegralModel.maximalCompactStatement` over the completion and transports
both assertions to coefficient points.

For the descendant inclusion $j:G_c\to G$, suppose two conjugators satisfy
$g'_v=k g_v j(a)$ with $k\in K_v$ and $a\in G_c(F_v)$. Then

$$
 u\in K_{c,v}(g') \quad\Longleftrightarrow\quad
 a u a^{-1}\in K_{c,v}(g).
$$

`descendantLevels_change` expands (1.5) and cancels $k$ and $k^{-1}$ in
$K_v$. It applies at any place. The existence of the factorization and
hyperspeciality of the resulting intersection under the discriminant
condition are separate local assertions.
