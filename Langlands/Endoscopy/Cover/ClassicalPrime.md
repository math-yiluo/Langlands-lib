# The classical prime factor without the discriminant

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§4.2, pp. 61–62, gives the prime convention (4.2.1) and then absorbs
$\Delta_{IV}$ into the normalization of orbital integrals and characters.
The prime convention uses the inverse endoscopic element. In the quasi-split
nonarchimedean setting, `classicalPrime` takes that inverse datum $D'$ and
uses the four terms of `pinnedWithoutIV` at a chosen admissible choice.
The function is zero if the ambient point is not strongly regular or no such
choice exists. This is a function on the two ordinary groups with the
splittings in the transfer data fixed. A further character twist may be
needed to pass to an auxiliary group.

`ClassicalPrimeStatement` assumes `IsInverseDatum D D'` and the Weil
quasi-split transfer data for $D'$. It asserts that the function $f$ is
nonzero exactly on the indicated locus and there agrees with the four-term
product at **every** admissible choice. For any absolute value $v$, the
discriminant ratio is nonzero and independent of these choices. The
five-term `deltaZero` for $D'$ is $f\Delta_{IV,v}$. Hence any factor
satisfying `IsWhittakerNormalizedPrime` with scalar $\varepsilon$ has
value $\varepsilon f\Delta_{IV,v}$ there.

The absolute value in `deltaZero` occurs only in the discriminant ratio.
As an algebraic specialization, the trivial absolute value makes the ratio
one on this locus. Thus $\varepsilon f$ itself satisfies that Whittaker
predicate with trivial absolute value, for every supplied scalar. This
specialization does not change the local field topology, reciprocity map
or choice of local constant. It supplies no construction of the root number.
