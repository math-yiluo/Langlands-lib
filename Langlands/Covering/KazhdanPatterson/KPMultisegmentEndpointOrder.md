# Ordering genuine multisegments by their final members

This module works with the cuspidal segments `KPCuspidalSegment` of the
Kazhdan–Patterson covers `G r = (K r).pointwiseMul (determinantTwist H c)` and
with the scalar values `scalarPowerClassValue` of `KPScalarPowerValues`. For a
field unit `a`, the value at the class of a representation is the scalar by
which the lift of `a ^ n I` acts on it.

## Norms along a segment

`KPCuspidalSegment.singletonAt Δ i` is the segment of length one at position
`i` on the cuspidal line of `Δ`. Its only member is the `i`-th member of `Δ`
(`singletonAt_memberClass_zero`).

`segmentLastMemberNorm a Δ` is the norm of the scalar value at the last member
of `Δ`. Let `|a| < 1` for the normalized absolute value of `F`. The `i`-th member
is the base twisted by the real power `|det|^(s (b + i))`, where `s > 0` is the
reducibility exponent and `b` is the start of `Δ`. The scalar value of the
member is the base value times `(|a|^(n r))^(s (b + i))`, with `r` the rank, and
the base value is nonzero. Hence
`KPCuspidalSegment.memberScalarNorm_strictAnti` states that the norms of the
member values strictly decrease in `i`. Consequently:

* `segmentLastMemberNorm_le_of_mem_support`: the final norm is the minimum of
  the norms on the support;
* `KPCuspidalSegment.eq_lastMemberClass_of_mem_support`: a member of the support
  attaining that minimum is the last member;
* `segmentLastMemberNorm_eq_of_support_eq` and
  `KPCuspidalSegment.lastMemberClass_eq_of_support_eq`: segments with equal
  supports have the same final norm and the same last member.

## Precedence and weak equivalence

The following results assume `hExp`: weakly equivalent bases of the same rank
have the same reducibility exponent.

* `segmentLastMemberNorm_eq_of_weakEquivalence`: weakly equivalent segments
  have the same final norm. Their final singletons are weakly equivalent, and
  `segmentScalarProduct_eq_of_weakEquivalence` equates their scalar values.
* `segmentLastMemberNorm_lt_of_weaklyPrecedes`: if `Δ` weakly precedes `Δ'`, then
  the final norm of `Δ'` is strictly smaller than that of `Δ`. On a common
  presentation, precedence makes the final position of `Δ'` larger.
* `KPCuspidalSegment.pos_eq_last_of_endpoint_weakEquivalence`: suppose the final
  norm of `Δ` is at most that of `Δ'`, and the final singleton of `Δ` is weakly
  equivalent to the singleton of `Δ'` at position `i`. Then `i` is the last
  position of `Δ'`.
* `KPMultisegmentOrdering.isPrecedenceOrdered_of_monotone_lastMemberNorm`: an
  enumeration with nondecreasing final norms is precedence ordered.

## Enumerations

`KPMultisegment.exists_endpointGrouped_of_labels` assumes `hExp` and a label
function on segments. Two segments get equal labels exactly when their final
singletons are weakly equivalent. Sorting lexicographically by final norm and
then by label gives an enumeration `d` of the multisegment of the same degree
with three properties:

* `d` is precedence ordered;
* positions with equal labels form intervals;
* if `i < j` have different labels, the final singleton of the `i`-th segment is
  weakly equivalent to no singleton of the `j`-th segment.

`KPMultisegment.exists_matched_precedenceOrdered` assumes `hExp` and weakly
equivalent multisegments `m` and `m'`. It gives lists `l` and `l'` enumerating
`m` and `m'` that are weakly equivalent position by position, and both
enumerations are precedence ordered. The proof pairs the segments by the given
matching and sorts the pairs by their common final norm.

## Source

Mínguez and Sécherre arrange an ordered multisegment into groups of segments
with a common end (5.3). They arrange that the end of a group lies in no segment
of a later group (5.4), and use this grouping for the multiplicity-one statement
Lemma 5.6. A. Mínguez and V. Sécherre, *Représentations banales de
`GL_m(D)`*, Compositio Math. 149 (2013), §5.3, (5.2)–(5.4), printed p. 690.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)
The precedence relation and the permitted enumerations are those of Kaplan,
Lapid, and Zou, Definition 7.3 and Theorem 7.5, printed pp. 1082–1084.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
This module derives the grouping for genuine multisegments from the strict
decrease of scalar norms, replacing the integer endpoints of a single line.

The formula for the scalar norm and its strict decrease on the cuspidal line are `KPCuspidalSegment.norm_memberScalarValue` and `KPCuspidalSegment.scalarNorm_strictAnti`. Their restriction to the members is `KPCuspidalSegment.memberScalarNorm_strictAnti`. [Ordering a genuine multisegment](KPMultisegmentPrecedenceOrder.md)
