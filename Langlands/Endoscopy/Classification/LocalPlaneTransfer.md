# Transfer for the Arthur plane of SO₃

`AubertFamily.PlaneRows` requires model comparisons on the ambient
plane and the two ordered factors for each component representative.
For zero the degrees are \((2,0)\). For the other representative they
are \((0,2)\). All comparisons use the same duality.

`LocalSystem.plane_of_rows` is an application of the argument of
AGIKMS §5.4 in this case. It assumes the character identities and
multiplicity freedom at the exchanged plane, the model comparisons,
the degree-zero endpoint condition, the twisted normalization, and the
two comparisons by finite combinations of matching tests. It yields
the prescribed pairing, multiplicity freedom, both character identities
with the indices on points, the unweighted trace formulas and the
negative sign of the twisted comparison.

The original and current trace formulas in `LocalPlaneTraces` remove
the component weights and express each comparison using the original
point index. For the principal identity, summing the individual
comparisons over the packet commutes with evaluating the common
combination of tests. The original principal identity applies to every
term. The model contributes a minus sign, as does the twisted
normalization.

For the second identity, expand the ordered product of sums into the
double sum over occurrences. `MatchingSum.eval_weighted_product`
commutes that double sum with evaluation of **one** combination of
matching tests. Thus both factors in a summand refer to the same old
matching pair. `Transfers.product_atKeys` uses the two identifications
of the twisted factor keys with the exchanged keys. The old endoscopic
identity at the aligned representative compares this product to the
ambient sum on the supported test. The two factor signs multiply to
\(-1\) in either order, agreeing with the ambient sign. Existence of
the matching combinations is an analytic input.
