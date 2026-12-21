# Affine comparison of the regular periods

`kpRankTwoRegularPeriod` proves `KPRankTwoRegularPeriodStatement`. The
argument uses the class decompositions and split height formula directly,
so the input is the orbital balance for the actual tests.

## Elliptic roots

For a root $x$ with regular elliptic power, `powerOrbitExtension` makes
the covering contribution an ordinary period at $x$. The centralizer
quotient is compact and the conjugacy orbit closed. Thus both truncated
class periods converge by `tendsto_rationalClassPeriod`. Choose evaluation
data for the orbital measure of this root and apply the unweighted part
of `KPRegularOrbitBalance`. It identifies the two limits, including the
common centralizer volume. Sum over `ellipticPeriodRoots`, a finite set.

## Split pairs

Apply `splitClassPeriod_affine` to the ordinary test and the extension
from the power orbit. The unweighted identity with the diagonal
centralizer measures cancels their slopes. Write each difference of
weighted split integrals as `orbitWeightDifference` by the extension
formula and `splitDiagonalMeasures_integral_weight`. In the resulting
sum over infinite and selected finite places, `linearOrbitWeight_normSplit`
identifies the weights to which the infinite-place equality applies.
Only the finite sum remains, with coefficient minus the split degree
factor. Finiteness of `splitPeriodPairs` gives simultaneous eventual
identities for all the paired split classes.

## Assembly

The ordinary remainder is zero by `ordinaryRemainder_iff` and the
regularity of every power occurring in the ordinary test. The same
regularity rules out distinct split entries with coincident powers.
Anti-genuineness reduces the covering remainder to singular classes for
large windows by `eventually_coverRemainderPeriod_eq_singular`, and the
covering support excludes those classes. Substitute these vanishings,
the paired split differences, and the sum of the ordinary affine formulas
into `splitPeriod_balance` and `outsideSplit_balance`. After subtraction
of the stated slope, the expression is eventually the stated constant
plus the elliptic balance, which tends to zero.
