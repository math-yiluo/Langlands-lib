# Union and intersection of weakly preceding genuine segments

For genuine cuspidal segments `A` and `B` (`KPCuspidalSegment`), `A.WeaklyPrecedes B`
means that `A` is weakly equivalent to a segment `E` that precedes `B`: `E` and `B`
are linked (neither support contains the other and their union is the support of a
segment), and for some segment `δ` with the support of `E`, occupying the integer
positions `[a, p)` of its cuspidal line, the interval `δ.interval b l` has the
support of `B`, where `a < b`, `p < b + l` and `b ≤ p`. In Kaplan, Lapid, and Zou,
Proposition 7.4 (p. 1083), when `Δ₁` weakly precedes `Δ₂` the socle of
`Z(Δ₁) × Z(Δ₂)` is `Z(Δ₁ ∩ Δ₂) × Z(Δ₁ ∪ Δ₂)`; this module constructs the segments
`Δ₁ ∪ Δ₂` and `Δ₁ ∩ Δ₂` with their degrees.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)

## Declarations

- `KPCuspidalSegment.WeaklyPrecedes.exists_union_intersection`: if `A` weakly
  precedes `B`, there are segments `E` and `U` such that `A` is weakly equivalent
  to `E`, `E` precedes `B`, the support of `U` is the union of the supports of `E`
  and `B`, and the degree of `U` is strictly larger than the degrees of `A` and of
  `B`. Moreover either the supports of `E` and `B` are disjoint and the degree of
  `U` is the sum of the degrees of `A` and `B`, or there is a segment `J` whose
  support is the intersection of the supports of `E` and `B`, and the degrees of
  `J` and `U` add up to the degrees of `A` and `B`.

- `KPCuspidalSegment.WeaklyPrecedes.union h` is the segment `U` chosen from this
  statement for `h : A.WeaklyPrecedes B` by choice, a presentation of
  `Δ₁ ∪ Δ₂`. `WeaklyPrecedes.degree_lt_union`
  records that its degree exceeds the degrees of `A` and `B`.

## Proof

Take `δ`, `a`, `p`, `b` and `q = b + l` as in the definition of precedence. The union `U` is the interval of `δ` from `a`
to `q` (`interval_support_union`), and the intersection of the supports is the
image of the integers in `[b, p)` (`interval_support_inter`). If `b < p` this is
the support of the interval `J` of `δ` from `b` to `p`; otherwise it is empty.
Linkedness means neither support contains the other, so both are strictly
contained in the support of `U`. A strict inclusion of supports on one cuspidal
line gives a strictly smaller number of members of the same rank, hence a
strictly smaller degree; weak equivalence preserves the degree. The degree
identities are `degree_inter_add_degree_union` and
`degree_union_of_inter_eq_empty` of `KPSegmentDegree`.
