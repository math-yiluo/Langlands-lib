# Integer weights for fine samples

Fix a compact open level $K$ and a finite-index normal subgroup $N$ of $K$.
`integralSampleWeight` pairs an integral Hecke element with an integer-valued
test $T$ by summing over its support in $G/K$, and within each coset over
representatives of $K/N$. There is no division by the index in this weight.

Suppose $T$ is right invariant under both $N$ and another finite-index subgroup
$J$ on these cosets. Compare the two sums inside a coset by summing $T(gxy)$
over $x$ representing $K/N$ and $y$ representing $K/J$. Fixing $x$ permutes
$K/J$ by left multiplication, while fixing $y$ permutes $K/N$ by right
multiplication using normality. The sums agree after cross multiplication
by the indices. Thus, over any field in which $[K:J]$ is nonzero, the sample
at $J$ multiplied by $[K:N]$ is the image of the integer weight.

For a finite set of double cosets, `sampleRegion` collects the single cosets
supporting their integral basis vectors. This region is compact. By the
coordinate formula of `LevelHeckeIntegralForm`, reduction cannot add to those
supports. For locally constant $T$ right invariant by $N$ on the region,
`ShrinksToOne.eventually_constant` supplies the second invariance as the
sampling subgroups shrink. Linearity gives `eventually_levelSample_eq_weights`
for arbitrary field coefficients and any test over that field agreeing with
the image of $T$ on the region.
