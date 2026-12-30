# Principal comparison for the discrete samples at zero

`Transfers.samplesOfRows` constructs the input of [DiscreteSamples](DiscreteSamples.md) at a `DistinctGood` key. It derives the comparison of extended GL traces at zero from the ambient principal transfer kernel and explicit data comparing measured orbital rows. This is an internal reduction before the construction of the packet.

## Three principal transfers

Write $P,N$ for the positive and negative keys of the fixed ordered choice at zero. `ZeroTraceRows` requires `PresentsRows` for the principal transfers at $x,P,N$. It uses [PrincipalTwist](PrincipalTwist.md) for the positive twist by the actual character of the choice and [PrincipalPoint](PrincipalPoint.md) for the negative group. For each ambient principal row $R$ there is a positive row $S_R$ and a unit $c_R$ satisfying `RowTwist` of [PrincipalOrbitTwist](PrincipalOrbitTwist.md). A negative row $U$ has a GL test $e$ with $U_{\rm GL}(e)=1$.

For each $R$, one linear functional on the ordered orbital vectors must give the following two evaluations.

* On the source vector of a connected test $t$ it gives the stable side of $R$ on the restriction of $t$.
* On the target vector of a pair $h$ it gives $c_R S_{R,\rm st}(h_+)\,e(1)U_{\rm st}(h_-)$, using the restrictions of the tests after transport to $P,N$.

These compatibility equations are geometric inputs. They do not involve the desired character values.

## From orbital vectors to traces

For an ordered `GLSum` over $t$ with GL tests $b_j,d_j$, `collapse` forms the ambient test

$$a=\sum_j d_j(1)\,\operatorname{send}(b_j).$$

`collapse_character` evaluates its character by the determinant twist and degree-zero trace formulas. For `collapse_row`, the point group gives $e(1)d=d(1)e$ for every negative test $d$, hence $e(1)U_{\rm GL}(d)=d(1)$. Apply each projection to the orbital vector equation. The two principal matches for each pair and the transfer-factor comparison identify the result with $R_{\rm GL}(a)$. If $g$ matches $t$ at the ambient key, $R_{\rm GL}(g-a)=0$ for all $R$. `zeroTrace` now follows from the kernel criterion in [PrincipalRowForms](PrincipalRowForms.md). This uses no principal packet identity for the two factors or the ambient key.

## Component conditions

`OrderedCuts.source_opposite` uses the support argument of [OrderedResidualProof](../CoTempered/OrderedResidualProof.md) directly on the measured integrals. Conjugating by the identity subgroup preserves membership in it. Thus the component condition on the source points forces every integrand to vanish for a test on the opposite component. In the absence of paired blocks the determinant of the all-ones vector equals the standard degree modulo two. This is zero for even orthogonal groups, as in the degree calculation of [ResidualDeterminant](ResidualDeterminant.md).

The construction still assumes the ambient principal kernel, the charts and row compatibilities, ordered geometry and kernel rows, reference generation and exchange of complementary representatives. It provides neither global product comparisons nor an assignment to the packet table.
