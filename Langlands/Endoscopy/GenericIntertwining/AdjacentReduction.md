# Reduction to adjacent block exchanges

This is the finite induction in the GL case of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §§2.1 and 2.3, especially pp. 41–42.
It is conditional on the integrals and the reductions for the individual
adjacent exchanges. The choice of original block labels is as in `BlockOrder`.

## Composition data

For a lift, `Lift.Segment` consists of an inducing representation, a map
between its source and target inductions, and Whittaker functionals on both
inductions for the same character. `Integral` requires smoothness of the
inducing action and the Weyl integral formula for the specified measure.
`Reduces` abbreviates `Lift.HasReduction` with these data.

For a product of lifts, `LiftProduct.Split` gives two operators and one
intermediate Whittaker functional. `left` and `right` use that functional
on the target of the first and the source of the second. The right endpoint
is the pullback of the original target functional along the map induced by
the representative alignment. `Split.reduces` uses the two reductions and
the measured quotient chart to construct `WeylReduction.mul`. The operator
product identity follows from this construction.

## Induction for block permutations

A `SegmentFamily` is a predicate on block shape, permutation, segment, and
table $C$ of complex numbers indexed by pairs of incoming labels.
`AdjacentSteps` requires the following facts about members of the family.

* Each member satisfies `Integral` for the specified `weylMeasure`.
* An adjacent exchange $s=(i,j)$ has a reduction with list $[C(i,j)]$.
* At a length-additive split $ws$ with $w$ nonidentity and $s$ adjacent,
  there are two operators and an intermediate functional as above. The two
  resulting segments belong to the family, with $C$ for the first and
  $C\circ (s^{-1}\times s^{-1})$ for the second on the permuted shape.

Let the field measure be σ-finite, Borel, invariant by translations and by
negation. For a nonidentity member and any `BlockOrder` list $l$,
`AdjacentSteps.reduces` gives a reduction with the list $l.\mathrm{map}(C)$.
The proof is by strong induction on the length of $l$. A tail with identity
permutation must have empty list by `BlockOrder.enumeration`, leaving the
adjacent case. Otherwise split, apply the adjacent hypothesis to the first
segment and induction to the tail, and compose by `Split.reduces`. The
signed GL lifts, closed source Levi, σ-finite quotient measures and the
measure-preserving chart are supplied by `weylMul`,
`BlockShape.isClosed_leviSubgroup`, `sigmaFinite_weylMeasure` and
`exists_weylProductCoordinates`. Composition of the two relabellings of the
tail gives exactly the prescribed list.

`AdjacentSteps.coefficient` chooses such an order, applies the coefficient
equation of `HasReduction`, and uses `BlockOrder.prod`. For every section
$f$ this gives

$$
 \left(\prod_{a\in\operatorname{Inv}(w)} C(a)\right)\Omega'(Jf)=\Omega(f).
$$

The result applies on the integral domain. Constructing a family with these
properties and continuing the resulting equation in the parameters are
separate analytic questions. The identity permutation is excluded because
the reduction uses at least one maximal step.
