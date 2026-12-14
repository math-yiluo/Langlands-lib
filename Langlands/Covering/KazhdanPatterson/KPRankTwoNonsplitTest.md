# Moving the test into the upper right chart

The reduction uses linear functionals invariant under `shift`, which sends $f(y)$ to $f(b^{-1}yb)$ for fixed $b$. `projected_test` identifies the weighted sum in [the transfer statement](KPRankTwoAffineTransfer.md) with the [anti-genuine projection](../../HarmonicAnalysis/Distribution/AntiGenuineProjection.md). The primitive root hypothesis gives the cardinality $n$ in the denominator.

For the nonsquare $d$ at the center of the parameter neighborhood, choose a unit $v$ with $(d,v)_2=-1$ by nondegeneracy. Take $b$ over $R(0,v^{-1})$, of determinant $v$ downstairs. By [scalar conjugation](KPRankTwoNonsplitSigns.md), on every lift of $d^{n/2}I$ the shifted test equals $cf$, where $c$ is the inverse character value at the image of $-1$. Faithfulness and characteristic zero give $c\ne1$. Thus `remove_scalar` replaces $f$ by

$$ (c-1)^{-1}(cf-\operatorname{shift}_b f). $$

This test vanishes on all those lifts and has the same value under every invariant linear functional.

For a test vanishing above a given scalar, `upper_test` takes the compact part of its support with projected lower left entry zero. Its image under the parameter map paired with the upper right entry misses the scalar parameters paired with zero. Indeed, a diagonal matrix with these parameters is the scalar (`scalar_of_diag`). Choose clopen neighborhoods $V,W$ of those parameters and zero with product disjoint from the image. Keep the part outside $W$ in the upper right entry. Cut the other part to parameters in $V$ and upper right entry in $W$, then conjugate by a lift of the permutation matrix interchanging the two basis vectors. Its new support also has nonzero upper right entry. The sum preserves every invariant linear functional depending only on values on a parameter fiber in $V$.
