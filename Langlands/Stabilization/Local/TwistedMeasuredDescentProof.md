# From individual links to descent on a set of parameters

`twistedMeasuredDescent` proves
[`TwistedMeasuredDescentStatement`](TwistedMeasuredDescent.md).
Use the Haar coordinates of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, II.1.15, vol. 1, pp. 257–258, and VIII.3.9,
vol. 2, pp. 968–969. The stable inputs carry dual Levi measure lines.
Their ordinary transfers sum to the source distribution in the dual
Levi line. Tests carry the ambient Haar line. Regular masses use the
square root of the absolute Levi discriminant and the chosen neutral
centralizer quotient measure.

## The link on a carried tuple

Apply [`twistedMeasuredRows`](TwistedMeasuredRowsProof.md) separately to
every Levi datum. The uniqueness assertions combine by function
extensionality. The center index ratios occur inside the individual
integrals. Each ordinary transfer is the transpose \(T_i^*\) of the
Levi test transfer, with no further weight.

The hypothesis `TransferLabels.Carries` supplies, for
each Levi datum \(i\), a finite set \(W_i\subseteq D\) whose inverse
image under the corresponding label map carries the stable input
\(d_i\). These sets can depend on \(i\). They provide exactly the
`CarriesOne` witnesses required by the individual links.

For such a tuple, `link_on_tuple` expands both sums by
`weightedFamilySum_apply`. By linearity and `MeasuredLink.compact_apply`
it suffices to evaluate one individual integral at \(f\) as
\[
   \sum_l H.\mathrm{IE}_l(T_i^*d_i)(H.\theta_l f).
\]
The sum runs over all levels, including the top. In the principal case
`Principal.link` gives this value by the ordinary link and the stable
bottom projection. In the transferred case the identification with
the auxiliary operator is needed only at \(d_i\). Applying it at \(f\)
allows `Transferred.link` to regroup the smaller stable links. These
are the two cases of VIII.4.1(i), pp. 970–972.

## Independence and the full kernel

In either case the formula is evaluation of `MeasuredLink.compact` on
the ordinary transfer. Thus equal transfers have equal weighted sums
on the specified locus, even when the two tuples use different finite
sets of labels. The strongly regular application in VIII.3.9 only
requires the single-transfer comparison over the specified regular
locus. The full kernel conclusion assumes this comparison on all
stable geometric inputs, including singular ones.

When \(D\) is the entire parameter space,
`geom_has_finite_support` gives a finite set of carrying labels for
each input by taking the labels of a finite set of orbit representatives.
Applying the formula to a tuple with zero transfer gives
the inclusion \(\ker(E.\mathrm{transfer})\subseteq
\ker(E.\mathrm{weighted}\,R)\). `endoscopicIntegral_transfer` and
the transfer image property now identify `E.integral R`, the descent
of these compact rows by the procedure of II.1.15, with `H.compact`
on the geometric submodule.

## A compact bound for each test

For a fixed test, take the union of the images of the individual
compact bounds under the auxiliary parameter maps. The maps are
continuous and there are finitely many Levi data. Invariance from
`twistedParameters` implies that a fibre over the complement misses
each relevant twisted conjugacy saturation. `twistedLift` supplies
tuples over a finite carrying set, including the singleton for a
regular point. The support estimates annihilate every term of each
lifted sum. This argument uses the link hypotheses only over the
chosen locus.
