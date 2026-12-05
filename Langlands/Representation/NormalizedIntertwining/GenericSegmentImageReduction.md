# Reduction of the image theorem for a generic segment

## Statement

`GenericSegmentImageReductionStatement` is the following implication, with the
same independent field and representation universe parameters `uF` and `uV`
in each proposition.

```lean
SquareIntegrableSegmentDiagramStatement →
  SegmentHeadProductIrreducibleStatement →
  TemperedHolomorphyStatement →
  LanglandsQuotientImageStatement →
  RefinedIntertwiningAtPointStatement →
  GenericSegmentImageStatement
```

The conclusion asserts holomorphy of the normalized reversal operator on the
segment of a generic unitary `π`, and identifies the image of every value as
an irreducible normalized product of the shifted segment heads.

## Origin of the implication

Write `b = a + k` and `π ≅ δ₁[v₁] × ⋯ × δ_q[v_q]` as in
`GenericSegmentImageStatement`. Refining the copies of `π` in the segment
`(b, …, a)` gives a list ordered first by the copy index `i = 0, …, k` and
then by the factor index `l`. The real exponent of `δ_l` at `(i, l)` is
`a + k − i + v_l`. These exponents decrease weakly within each copy because
`v` is antitone and strictly between successive copies because any two shifts
differ by less than one. This ordering gives the inversion inequalities in
`TemperedHolomorphyStatement`. Pointwise refinement then transfers holomorphy
to the operator on the copies of `π` and relates each pair of values by a
commuting square of intertwining equivalences.

For `SquareIntegrableSegmentDiagramStatement`, regroup the refined list by `l`.
Each group is a centered segment with exponents `k/2 − i` and outer shift
`a + k/2 + v_l`. The copy-ordered exponents and the outer shifts both satisfy
the diagram's difference bounds. The lifted reversal factors through the
regrouping, reversal inside each group, and a final permutation that preserves
the resulting order inside each group. `LanglandsQuotientImageStatement`
supplies the centered segment heads as images of the individual reversal
values. A common determinant twist on each segment carries its head to the
head of `δ_l[v_l + b] × ⋯ × δ_l[v_l + a]`.

The square-integrable segment diagram realizes the refined image as the image
of a nonzero map from the normalized product of these shifted heads.
`SegmentHeadProductIrreducibleStatement` makes that product irreducible, so
the map identifies the product with the image. Uniqueness up to isomorphism
of the heads gives the description for each choice of heads. The pointwise
commuting square identifies the outer image with the refined image.

## Source

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci.
École Norm. Sup. (4) 22 (1989), 605–674. The argument for the refinement and
the segment image is in §I.11, printed pp. 641–642, with the single-segment
case on p. 642. The other inputs are §I.8, Lemma (ii), p. 634 as used in §I.10,
pp. 639–640, §I.9, Proposition, p. 638, §I.1 (2), p. 607, and §I.2 (1),
p. 609. [Numdam edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)
