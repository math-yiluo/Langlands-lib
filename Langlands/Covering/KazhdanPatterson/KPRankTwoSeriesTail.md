# Comparing spectral series with a fixed exterior

`SeriesIntegrable μ p` requires each term of a family of complex functions to be integrable and the sum of the integrals of their norms to be finite. It is preserved by restriction, almost everywhere equality of the family and addition of two measures satisfying the condition. For a countable family the sum is integrable. On a product of two s-finite measure spaces, `SeriesIntegrable.integral_eq` identifies its integral with `cutoffSeries` by interchanging sum and integral and using Fubini.

`tendsto_cutoffSeries_sub` is a measure-theoretic consequence for truncation. Suppose measurable sets $D_R$ eventually contain each point of the first space. Let $p$ satisfy the condition on each restricted product and let $w$ satisfy it on the whole product. For all sufficiently large $R$, suppose the family $t_R$ equals $p$ over $D_R$ and $w$ elsewhere. Then $t_R$ satisfies the condition globally for all sufficiently large $R$, and its series of integrals differs from the restricted series for $p$ by a quantity tending to zero.

The proof splits the product measure into its two restrictions. The difference is exactly the integral of the sum of $w$ multiplied by the exterior indicator. Its limit follows by dominated convergence with the norm of that sum as majorant. This leaves the interior masses free to grow with the radius.
