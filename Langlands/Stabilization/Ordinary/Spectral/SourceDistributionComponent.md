# Spectral components defined by local character distributions

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
pp. 62–65, takes a component in one of two bases of tempered virtual
characters. On a fixed height class he studies translates of unipotent
orbital integrals. This module gives a distribution-level criterion for
the decomposition and the action on such a component.

For a function \(\omega\) on the central points, `sourceCharacterSpan`
is the span of admissible character distributions with prescribed action
on the period subgroup and action by \(\omega(k)\) at the inverse of
each central \(k\) of valuation zero. An irreducible admissible
representation with the prescribed period action gives such a
distribution for some \(\omega\), by `admissibleSchur_centralCharacter`
and the comparison of rational and group centres. Restriction to one
height slice sends the entire span into `sourceTraceSpan`, by linearity.

For a given set of outside distributions, `sourceDistributionComponent`
consists of tests supported on a class \(q\) and annihilated on its
representative slice by these distributions. A test supported there is
its own cut, so the representative slice and the sum of all slices agree.
Consequently the component is also the corresponding subspace cut out
by the full rows. `sourceSpectralTests_eq_iSup_distributions` identifies
the common kernel of the full rows with the sum of these components
when the outside span is stable under all unitary quotient twists.

`sourceDistributionTransform` evaluates a family of distributions on the
slice. The same support calculation identifies its values with the
full rows. Assume each outside distribution and each distribution on
the parametrized component belongs to some `sourceCharacterSpan`.
The function \(\omega\) may vary with the distribution. Assume also
finite character sums for evaluations along the connected parameter
group, and the indicated Fourier densities at one central point when
the class meets the centre. Restricting the distributions to the slice
and applying `sourceOrbitExpansion_of_traces` proves
`sourceOrbitExpansion_of_distributions`. These hypotheses leave the
choice of spectral basis, the verification of twist stability and the
analytic density formula to the application.
