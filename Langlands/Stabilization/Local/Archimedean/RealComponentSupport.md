# Support of the difference on a real K-space

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.7.4, p. 1108, the compactness deduction after (2) uses the bound
IX.5.13(3) on the left of (1). `RealComponentSupportStatement` separates
this deduction from the proof of (1). It uses the component sum and the
individual endoscopic integrals of IX.6.10. Both start with the weighted
pairings of `RealIntegralNode`.

Let `Z` be the space of almost compact Levi classes in fixed measure
coordinates. For each component `p`, `RealComponentChart` supplies a
projection to the actual almost compact quotient, the inclusion of compact
classes, and evaluation by height cutoffs as in `RealSupportDetection`.
`realCompactClasses` is the intersection of the inverse images of the
compact subspaces. The index set is finite in the statement.

The chart embeds each distribution in `regular` as a distribution with only
one nonzero component. This set models the distributions regular relative
to the ambient group. The orbital span used for support detection contains
all the regular source forms on the Levi itself. The hypothesis `extend`
passes a vanishing bound on the smaller set to a distributional bound on
that span. This is a separate geometric hypothesis. `RealLevi.Avoids` means
that the distributional support misses the twisted conjugates of the given
set. `Matches` requires a decomposition into transfers which avoids given
compact sets on the endoscopic Levis once the distribution avoids some
compact set on the component. The decomposition may depend on those sets.
This is the support control used in the transfer argument, formulated only
for the component and compact sets in question.

Suppose the ordinary weighted integrals on each component satisfy their
bounds and `Matches` holds. Fix a test class `f` and a class `q` whose
projections have finite translates. Assume that on each embedded regular
distribution the endoscopic sum minus the ordinary sum at `f` equals the
evaluation of `q`, for every decomposition. Then `q` belongs to
`realCompactClasses`. In (1) it is the endoscopic compact theta value minus
the ordinary one. The statement assumes the indicated real integral and
support detection results and does not establish transfer support or the
extension premise.
