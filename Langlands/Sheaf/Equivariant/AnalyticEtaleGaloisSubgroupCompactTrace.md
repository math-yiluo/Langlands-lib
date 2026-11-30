# Relative compact trace from a common analytic Galois cover

## Setting

Let $K$ be a complete ultrametric normed field, and let $Y$, $V$ and $X$ be localized analytic spaces over $K$ with maps $p\colon Y\to X$, $q\colon Y\to V$ and an étale map $f\colon V\to X$ such that $q$ followed by $f$ is $p$. Let `G` be an analytic Galois cover structure on $p$ with deck group $\Gamma$, let $H\subseteq\Gamma$ be a subgroup, and let `P` be an analytic Galois cover structure on $q$ with deck group $H$ whose deck map at each $h\in H$ is the deck map of `G` at $h$. The coset space $\Gamma/H$ is finite, with a chosen `Fintype` structure.

The coefficients are sheaves of modules over a fixed commutative ring $R$ on the ordinary analytic étale sites of $V$ and $X$; the module carriers lie in the universe of these sites. Restriction $f^*$ along the étale map $f$ is `EtaleSite.restriction` on these sheaves of modules. The underlying spaces of $V$ and $X$ are Hausdorff. Compact supports on $V$ use a chosen normed extension field $L_V$ of $K$ and on $X$ a chosen normed extension field $L_X$ of $K$. For each of the two spaces, every point with values in the chosen field satisfies the étale point axioms `EtaleSite.PointAxioms`, and these points project surjectively onto the underlying space. Both conditions are explicit hypotheses: surjectivity of the projection alone does not give the lifting axiom of a geometric point. For the derived constructions, `ModuleCat R` has a derived category (an instance argument `HasDerivedCategory`).

## Traces

The relative sheaf trace `subgroupSheafTrace` of the Galois tower sums over the cosets $\Gamma/H$. For a sheaf $F$ on $X$:

- `etaleSubgroupCompactSectionsTrace` is the induced map $\Gamma_c(V,f^*F)\to\Gamma_c(X,F)$ on compactly supported sections, natural in $F$.
- `etaleSubgroupCompactComplexTrace` is the induced map $R\Gamma_c(V,f^*F)\to R\Gamma_c(X,F)$ in the bounded-below derived category of $R$-modules, natural in $F$. It applies the derived compact trace `etaleCompactComplexTrace` for an étale map to the section trace. That construction uses that restriction along an étale map is exact and preserves injectives.
- `etaleSubgroupCompactCohomologyTrace` is the induced map $H^d_c(V,f^*F)\to H^d_c(X,F)$ in each degree $d$, obtained from the complex trace through the natural identification of the cohomology of $R\Gamma_c$ with the right derived functors of compactly supported sections.

## Degree laws

Assume that $f$ is proper on underlying spaces. The existing proper pullback maps $\Gamma_c(X,F)\to\Gamma_c(V,f^*F)$, $R\Gamma_c(X,F)\to R\Gamma_c(V,f^*F)$ and $H^d_c(X,F)\to H^d_c(V,f^*F)$ are then defined. Composing each with the corresponding trace is multiplication by the number of cosets $|\Gamma/H|$:

- `etaleSubgroupCompactSectionsRestriction_trace` on compactly supported sections;
- `etaleSubgroupCompactComplexRestriction_trace` on the bounded-below compact complexes;
- `etaleSubgroupCompactCohomologyRestriction_trace` on compact cohomology in each degree $d$.

The section law follows from the sheaf law `unit_comp_subgroupSheafTrace`, that the restriction unit followed by the relative trace is multiplication by $|\Gamma/H|$. The complex and cohomology laws follow from the section law by the derived comparison and additivity of right derivation and homology.

`isProperMap_of_finiteGaloisFactorization` states that when $\Gamma$ is finite the map $f$ is proper on underlying spaces. For finite $\Gamma$ the full cover map $p$ is proper by `AnalyticGaloisCover.isProperMap`, the map $q$ is continuous and surjective, and properness of $f$ follows from properness of the composite $p=f\circ q$ by Mathlib's `isProperMap_of_comp_of_surj`.

## Sources

Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993), §5.1, pp. 96–98, defines sections with compact support on Hausdorff spaces and compact cohomology as their right derived functors. Theorem 5.4.1(d), p. 107, gives the degree law for a finite map of constant rank, and p. 109 describes the induced trace on compact cohomology. This module specializes these constructions to the intermediate étale map of an analytic Galois tower, where the trace is the coset sum and the degree is the subgroup index.
