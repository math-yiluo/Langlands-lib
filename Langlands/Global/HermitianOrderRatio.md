# Matching line levels and the adelic comparison

`frameLineLevel σ a Λ M` is the set of finite adelic isometries $g$ of
the line of coefficient $a$ for which $a(g-1)\in M\widehat\Lambda$.
For two coefficients and two finite Haar measures,
`MatchedFrameLineLevels` requires equality of the corresponding masses
on a family cofinal for divisibility. Thus for every positive integer $L$
there is a nonzero multiple $M$ of $L$ at which the two masses agree.

Assume the rational algebra is finite dimensional and simple, every
nonzero element is a unit, the involution $\sigma$ is of the second kind,
and the rational order $\Lambda$ is full and stable. Compare a symmetric
unit $a$ with the coefficient $a'=1$. Given real line twists and a real
basis of the skew subspace for $\sigma$,
`MatchedFrameLineLevels.line_mass_eq` gives real Haar measures on the two
line groups with equal product masses on their respective rational
fundamental domains. Each real exponential density for the corresponding
skew trace form is the reciprocal square root of the absolute Gram
determinant in the line basis transported from the given basis.

The proof uses `exists_adelicFrameComparison` to obtain a divisibility
condition and chooses a matching level satisfying it. The resulting
lattice is compact open by `adelicFrameOrder_compact_open`.
`order_projection_ratio` applies `exists_commonFrameProjectionRatio`
using the common filtration and complementary twist. It also supplies
both half product inclusions on the full level. The line subgroups in
`HasFrameProjectionRatio.line_mass_eq` then have exactly the defining
membership conditions of `frameLineLevel`. Their matching masses and
the common positive ratio give the asserted comparison.
