# Rational matching for the original operator in mixed GL cycles

`Langlands.Endoscopy.Tempered.MixedRationalStatement` provides the target side of
[`MixedBlockChartStatement`](MixedBlockChartStatement.md) for a `ProperInduction`.
The lift, the operators on the support classes and the source coordinates are
fixed throughout. In `pointTrace T 1` no residual translation is made. The
cycle coordinates allow repeated factors and do not require that the individual
GL parameters be irreducible and self-dual.

## Matching and character data

The residual datum has ordered cuts `Y` and a `ProductChart` for a rational
local matching `m` over a nonarchimedean local field of characteristic zero.
Assume local solutions for `m` and the span condition `Y.GridSpan`. Then
`OrderedResidual.Geometry Y` holds.

For each cycle use a power of the one-block group with product Haar measure
and continuous endomorphism, together with a target group and a finite weighted
family `J` of irreducibles on it. The single transfers `HasSingleTransfer` are
inputs, including their orbital integrals and comparison with `J.stable`. A
measured product isomorphism on the target gives a family `M` realizing the
products of labels and weights in the sense of `OrderedCycles.Realizes`.

For **any** such `M`, take a full rational local matching `n` and maps `src` and
`tgt` to its test spaces. Assume second countability for the two residual target
groups. For every original source test and every target test supported on the
two residual identity subgroups, assume the following conditions.

* A match for `n` gives the defining trace identity with `M.full` on the target.
  This is a sum of characters of actual three-factor tensor products, weighted
  using `M` and the two `ofPacket` families. The source uses the inverse residual
  point index and the Arthur weights. `ofPacket` uses the inverse point index
  of each respective target group.
* In the given GL coordinates the residual slices have representatives for `m`
  satisfying `SourceTest` and `TargetTest`. The full rational quotient integrands
  split via `OrderedMatching.Charts` with scalar `LeviIndex.ratio` on the source
  relative to the target. This includes coverage of all full regular rows.

Then `MixedLevi.CycleTarget T 1` holds with the specified coordinates and single
relations. In particular the iterated orbital equalities suffice for the
point-index trace identity, and the target distribution has the product formula
on tensor tests. The assertion does not construct the quotient charts, the
single transfers, the maps to test spaces or the defining normalization.

## Origin

AGIKMS, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.10,
p. 30, normalizes the paired extension by matching orbital integrals. Lemma
6.3.1, pp. 106–107, uses factorization in a maximal parabolic. Appendix D.2,
pp. 181–182, uses that comparison and distinguishes connected restrictions.
The statement here is a derived reduction in the point-index convention of
[`LeviIndex`](../CoTempered/LeviIndex.md). The bare sums in the display
on p. 30 do not by themselves give the indexed identity assumed here.
The reduction uses the rational comparison of
[`OrderedMatching`](../CoTempered/OrderedMatching.md) and the character
factorization of [`OrderedNormalization`](../CoTempered/OrderedNormalization.md)
for arbitrary proper induction without requiring a signed presentation of the
whole parameter.
