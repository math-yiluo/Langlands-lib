# Rational quotients on finite central coverings

Let \(G\) be an affine group scheme over a number field \(F\).
For a finite central covering \(\pi:E\to G(\mathbb A_F)\) and a rational
lift \(\sigma\), `rationalQuotientProjection` is the natural map from
\(\sigma(G(F))\backslash E\) to \(G(F)\backslash G(\mathbb A_F)\).
The generic split-homomorphism argument in `SplitCoverLeftCosetProjection`
gives properness of both projections when \(E\) is a topological group.
In particular compact sets of adelic representatives have compact
inverse images on the covering.

The covering is Hausdorff. Distinct projected points can be separated
downstairs, and two distinct points in one fibre belong to disjoint sheets
of a covering chart. When \(G\) is locally of finite type over \(F\),
`AdelicGroupRationalTopology` gives discreteness of the rational subgroup
in the adelic group. The lifted subgroup projects continuously and
injectively into this discrete subgroup, so it too is discrete. It is
closed when \(E\) is a topological group.
