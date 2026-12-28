# A measured formula for the regular stable sum on restrictions

This computes the stable orbital sum of Arthur, *A stable trace formula I*,
§1, (1.6), on the restrictions used in the product construction of
*A stable trace formula III*, §3, pp. 39–41. The normalization is
`DistributionBasis.RegularNormalization`, which supplies the orbital
ratios and the criterion for stable nullity.

For a regular stable class $\delta$, `FactorChoice` selects one measured
index per distinct ordinary local orbit in each projection. Such choices
exist if the local families cover the strongly regular points. Indeed,
each projection comes from an ordinary member of $\delta$, and its lifts
are strongly regular at every place. Given the choices, `indices`
assembles a tuple $q(p)$ from a combination $p$ of projections.

`admissible_indices` proves that $p$ admits a point in the height domain
if and only if the chosen tuple lies in that domain. For the nontrivial
direction, the bijection of `RegularOrbitFactors` identifies $p$ with
an ordinary class $c(p)$, and the projection criterion puts the chosen
point in the same class. In particular this test is independent of the
representatives.

Write $r(p)$ for `productRatio` at this point, comparing the product
of the local quotient measures with the orbital basis element for
$c(p)$. For a function $f$ in the image of restriction that also belongs
to the test space of the given distribution basis, `stableSum_apply`
proves
$$
 \sum_{p\ {\rm admissible}} r(p)^{-1} O_{q(p)}(f)
     = \sum_{c\in\delta.\mathrm{orbits}} B_{\rm inv}(c,f).
$$
Here $O$ is integration in `heightTests`. The proof applies the measure
ratio on each term and reindexes the sum by the orbit bijection.
`factorSums_kernel` therefore detects stable nullity by the simultaneous
vanishing of these measured sums on the restricted quotient. Neither
unconditional admissibility of all combinations nor factorization of
the ratios is needed for this formula.
