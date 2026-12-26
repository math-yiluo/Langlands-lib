# Recovering the transpose of induction at exceptional constituents

Arthur, *A stable trace formula I*, §3, pp. 45–46, (3.11)–(3.12),
describes the measure using induced families and the generic
restriction using Weyl cosets. In §10, pp. 144–146, Proposition 10.7
relates coefficient differences to distributions. This module gives
a sufficient criterion for passing from almost-everywhere equality
to pointwise equality within a specified class of induction sums.

## Continuous weights and the transpose

Fix the ambient Levi $N$ and `InducingFamilies` $P$. A
`ContinuousInduction` has continuous complex weights $w_{M,\rho}$
on each relative twist axis. The transpose `coefficient` at $\pi$
is
$$
\sum_{x\in P.\mathrm{Occurrence}(N,\pi)}
  \frac{|W_0^{M_x}|}{|W_0^N|}\,w_{M_x,\rho_x}(\xi_x).
$$
`proper` uses the same formula with $M_x<N$. Each constituent
copy has its own index. The definitions use `tsum`. The comparisons
of these sums via equality of every entry do not imply convergence
of an infinite transpose.

`Regular` for $M\le N$ requires that at almost every twist of each
discrete class the occurrences of the chosen branch be indexed by
the relative Weyl cosets, with the same weighted contribution as
the original branch. `generic` counts these cosets. Their cardinality
cancels the Weyl ratio, so the coefficient pulled back to the axis
agrees almost everywhere with the given continuous weight.

`induced_ae` extracts equality under the pushforward sum for a
single Levi from equality under the spectral measure. Each measure
weight is nonzero. `weight_eq` pulls the equality back to each
axis. Its Haar measure gives positive mass to every nonempty open
set, so the continuous weights agree everywhere. Applying this to
each occurrence proves `entry_eq` and `coefficient_eq`, without a
continuity assumption on the transpose. `of_integrals` first obtains
almost-everywhere equality from equal integrals on every measurable
set of finite measure after multiplication by an almost everywhere
nonzero factor making both functions integrable.

## Proper terms alone

`proper_eq` compares proper sums using equality of full coefficients
under each proper induced measure. `proper_ext` instead needs only
equality of the proper sums almost everywhere for `properMeasure`,
the sum of the proper parts in (3.11). It requires regularity only
on proper axes and assumes that singletons there have measure zero.

For a fixed inducing class and target $\pi$ with finite transpose,
`finite_twists` sends a twist producing $\pi$ to its first occurrence
copy. This is injective. The generic Weyl description ensures that
the transpose at the branch value is finite almost everywhere.
The discrete target classes are countable. Consequently
`avoids_diagonal` excludes them almost everywhere on such an axis,
and `generic_proper` gives the same recovery of continuous weights.
`proper_ext` then sums over all proper occurrences, including any
at discrete labels.

## Ordinary specialization

`ordinary` takes `OutsideData.weight`. On each proper axis the
local models and finite-profile bounds of `SphericalFibres` give
a finite outside fibre. `continuous_weight` composes the analytic
outside factors with the continuous parameter map and takes this
finite sum. At $M=N$ the weight is constant by `weight_self`.
`ordinary_regular` uses the discrete and outside transports in
`OutsideData.Regular`. `null_axis` uses the measurable equivalence
to a real vector space with additive Haar measure to show that
singletons are null whenever the relative twist group is nontrivial.

`recover_ordinary` compares full transposes under regularity on all
axes. `recover_proper` compares a proper transpose with
`spectralCoefficient` minus its discrete diagonal. It uses nontrivial
proper axes and regularity only there. Finiteness of the transpose
is assumed at the discrete labels to split off the diagonal. At all
other labels that diagonal is empty. The conclusion holds for every
target, including exceptional parameters.

The criterion presupposes a continuous inducing description on the
same occurrence system for the object being compared. It leaves open
its construction for endoscopic transfer and the derivation of the
required localized equalities from trace formula tests.
