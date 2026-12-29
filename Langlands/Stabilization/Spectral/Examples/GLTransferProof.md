# Proof of the twisted GL(n) transfer identity

`glTransfer` proves `GLTransferStatement`, the coefficient form of
corollary (1) in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, II, X.8.3, p. 1245. The passage from traces to coefficients
uses the additional finite separation hypothesis `SeparatesPair` at the
fixed level.

Compare coefficients at a target index \(i\). By the bounds on each
transfer row and uniqueness of the infinitesimal and spherical transfers,
every nonzero entry of a row mapping to \((\nu,c^V)\) has those two target
labels. If \(i\) lacks either label, `part_ne_zero` forces its discrete
coefficient to vanish and every summand of `transferredPart` vanishes
there too.

Suppose \(i\) has both labels. First choose the displayed compact types
from `SeparatesPair`. For each datum active at the level, `finite_incidence`
gives finitely many pairs of a source label pair and a target index with
nonzero row entry visible on these types and destination \(\nu\). Take
the union of the target projections over all active data and include the
discrete index `X.index`. The separation hypothesis now gives a test \(f\)
of those types with the outside unit, nonzero character value
\(t=\operatorname{tr}\pi_i(f)\), and zero character on every other index
in this finite set having the two labels.

Choose matching tests by `adelicPairTrace`. In `SphericalMatch.comparison`
for a matching source pair, any nonzero product of a row coefficient and
a character value would witness visibility on the chosen types. By the
label calculation and separation, only \(i\) can contribute. Thus the
source trace is the evaluation \(a\mapsto t a_i\) on that row. The proof
realizes this evaluation as a `LeviEvaluation` with active set \(\{i\}\),
a single point with Dirac measure and factor one. This verifies
`WeightedComparison` and lets `adelicWeightedTransfer` sum over the source
pairs for each active datum \(j\), giving
\[
  \mathrm{stableValue}_j = t\,(\mathrm{transferredPart}_j)_i.
\]
The discrete trace equals \(t\) times the discrete coefficient at \(i\)
because `X.discrete` has one term and the separating set included its
index. Substitution in the restricted trace identity of `glProjection`
and cancellation of \(t\ne 0\) prove the coefficient identity with the
same `selectedData` and the original weights.
