# Invariant comparison by p-adic height descent

This is a conditional calculation for the local spectral forms of
Arthur, *A stable trace formula I*, §6, pp. 88–89. We follow the
compact expansions, descent to tempered inducing traces and
cancellation of the proper Levi terms in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2,
X.4.4–5, pp. 1191–1196. The comparison uses the regular geometric
input and compact theta construction described in `PadicTraceGeometry`.
The shifted height convention follows Arthur, *Intertwining operators
and residues I. Weighted characters*, §7, p. 50.

## Height fibres and the two centre ratios

`PadicHeightPiece` specifies the compact trace lines at one point
of a height fibre. It includes the height axis modulo central
heights, the integration measures, shifts, chamber data, regularity
almost everywhere on each shifted axis and integrability of the
phased summands. `original` takes the chamber mean of the ordinary
coefficients. `stable` does so for one translate before weighting.
`expansion` applies `PadicTraceGeometry.shifted_eq`.

Write \(w(D,E)\) for `Elliptic.weight`. Let \(G_t\) be the datum
of a translate of the piece, \(M_1\) its inducing datum, \(G_a\)
the datum of its parent in the ambient expansion and \(M_0\) the
ambient inducing datum. Twice applying `Elliptic.weight_factor`
gives
\[
 w(G_t,M_1)=w(G_a,M_0)\,w(M_0,M_1)\,w(G_t,G_a).
\]
`fibre` sums the shifted stable values over the preimage of \(a\)
with the last two factors. `regroup` partitions the finite sum by
the parent map. Applying the first factor and summing over \(a\)
therefore recovers `original`. Empty preimages contribute zero.

## Descent and cancellation

`PadicInvariant` fixes a compact orbital class and a local comparison
for the Weil group of the given field. It uses ordinary recursion,
stable compact expansions and factorization of the stable forms
through the stable projections. Its `comparison` supplies the
compact theta comparison using the p-adic geometric intervals.

`Descent` requires a finite set of inducing terms with coefficients,
measured height fibres, pieces and parent maps. It specifies the
ordinary compact expansion by the integrals of `original` and the
stable expansion separately at each ambient translate by integrals
of `fibre`. Each such fibre contribution must be integrable.
`Descent.Regular` requires the measured regular comparison on the
ambient interval and almost everywhere on the height fibres.
`Descent.compact` exchanges the finite sums, brings the elliptic
weights under the integrals, then uses `regroup` almost everywhere.

`Descent.invariant` applies `SpectralComparison.compact_iff`. This
cancels the matching proper Levi terms of the two compact expansions.
For a family closed under both changes of ambient group to smaller
rank, `invariant_eq` discharges those equalities by well-founded
induction. `on_test` uses the compact comparison at the top Levi to
evaluate the resulting equality on every representative of the
chosen compact class.

## Subtraction

`residual` subtracts the chosen proper terms from the invariant form
as in the spectral version of (6.3), pp. 83–84 and 88. On a test
where the comparison holds, `residual_eq` leaves exactly the
complementary sum. `residual_zero` uses matching and determination
in the stable target quotients and the kernel condition on the stable
forms. It gives zero if the remaining transfer rows vanish on the
given representative, in particular if no translate remains.

The input expansions, choices of contours and rank identifications
still have to be realized for the representations and tests under
consideration. In the principal case application to unstable tests
also requires that their stable orbital vanishing imply the indicated
row vanishing. This calculation concerns transferred inducing data.
Recovery of individual representation labels requires inversion.
