# Admissibility from compact support modulo a central subgroup

`Langlands.ZCompact.ZCompactAdmissibilityStatement` concerns a smooth
irreducible representation $\rho$ of a locally profinite group $G$ on a
vector space $V$ over any field $k$. Here $G$ is Hausdorff, locally compact
and totally disconnected. The subgroup $Z$ is closed and central.
`AlmostFG Z` asks for a compact open normal subgroup $Z_0$ of $Z$ with
$Z/Z_0$ finitely generated. Normality is automatic since $Z$ is abelian.

For a compact open subgroup $J$ of invertible pro-order in $k$, write $e_J$
for `Langlands.Compact.normalizedAverage`. Invertible pro-order means that
every finite discrete continuous quotient has order invertible in $k$.
The average projects onto $V^J$. For $x\in V$, consider
$$
 f_{J,x}(g)=e_J(\rho(g)x).
$$
`BoundedMod Z` asks that the image in $G/Z$ of the set where this function
is nonzero lie in a compact set. The image itself is then compact by
`boundedMod_iff_isCompact` and the central equivariance of $e_J$.
`IsZCompact ρ hρ Z` requires a single identity neighborhood $W$ such that
this bound holds for every such $J$ contained in $W$ and every $x\in V$.
The compact set can depend on both $J$ and $x$.

The statement has two conclusions.

* Fix one such $J$ and one $x$ whose $G$-orbit spans $V$. The bound on
  $f_{J,x}$ alone implies $\dim_k V^J<\infty$. The vector $x$ need not
  belong to $V^J$.
* Suppose at least one compact open subgroup has invertible pro-order in
  $k$. Then `IsZCompact ρ hρ Z` implies `Langlands.IsAdmissible ρ`, which
  includes finite dimensionality of $V^U$ for every open subgroup $U$.
  The existence hypothesis ensures that the range of small subgroups
  in the support condition is cofinal in the identity neighborhoods.

## Source

G. Henniart and M.-F. Vignéras, *Representations of a reductive p-adic group
in characteristic distinct from p*, arXiv:2010.06462v3,
`henniart-vigneras-2010-06462-v3`, SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`.
See Definition 3.1 on p. 6 for the condition on $Z$, §3.1 on p. 7 for
smoothness and admissibility, and §3.3, last paragraph on p. 8 and opening
paragraphs on p. 9, for the ambient pro-order hypothesis, $e_J$ and
$Z$-compactness. The second conclusion is Proposition 3.8 on p. 9. The
first isolates the one-subgroup implication of the cyclic generation
argument immediately preceding the proposition and the finite extension
argument applied to a nonzero fixed space. The zero fixed space already
has finite dimension.
