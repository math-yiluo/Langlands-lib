# Cancellation of a common central projection

For a regular chart $Z$ of the ambient group $G$ in an ordinary context
$C$, `C.SplitsOver Z f` prescribes a function $f$ from the Galois group
to $G(K)$. Take any unit-valued family on characters agreeing on the roots
with the differentials evaluated at the chart point. For every family on
the simply connected preimage torus agreeing with those values on the
pulled back roots, the condition asks for a locally constant splitting
cocycle for `C.pinSC` whose projection to $G(K)$ equals $f$ pointwise.

`OrdinaryGeometry.one_of_splitsOver` concerns two direct images in the
same ordinary context over a nonarchimedean local field with algebraically
closed separable closure $K$. Assume the root compatibility `CarriesRoots`,
identity twist and trivial twisting cochain. If both target charts satisfy
`SplitsOver` for the same central-valued $f$, then the transfer factor
being one at the second pair implies that it is one at the first pair.
The existence of these splitting representatives is a hypothesis.

The argument derives this comparison from the ordinary relative factor.
Transport the relative value to the diagrams with identity lift. The
relative cocycle is then trivial. For each diagram one may compute
$\Delta_I$ using the splitting cocycle supplied by `SplitsOver`, by
`FactorChoice.I_eq` and existence of the torus pairing.

To compare the two evaluations, copy the first cocycle into the second
preimage torus. Indeed the common projection lies in the second torus,
so the intersection defining its preimage supplies the new coordinates.
Injectivity of the inclusion into the cover gives local constancy and the
cocycle law. These new coordinates give the same class in the second
ambient torus as the original second cocycle. The realization of the
adjusted dual point and `FactorChoice.restriction_eq` exhibit the second
parameter as a pullback from that torus. Naturality of the pairing therefore
leaves the second value unchanged under this replacement.

Centrality of the projection implies centrality of the lift by
`Weil.Inner.central_of_coverPoints`. The two copies now have equal images
in the relative quotient because its kernel is the antidiagonal center.
The two restrictions of the relative dual parameter are precisely the
parameters in the two evaluations. Applying naturality again gives equal
values of $\Delta_I$, so the relative factor is one.
