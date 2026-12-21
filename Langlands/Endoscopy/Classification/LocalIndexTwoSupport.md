# Rational support for the index-two packet operator

The full orthogonal normalization in AGIKMS §5.4 uses the rank of a
support on the identity component. `ExtensionSystem.RationalSupport`
connects the index-two construction of the Appendix B operator with
the rational Levi used in the packet comparison.

For a fixed extension system, the data consist of a rational chart
on the distinguished open subgroup, a bijection of the index set with
its simple roots, identification of the center exponent with the
split-center rank, and a cuspidal series for the indicated subset of
roots on each pulled-back constituent. `componentMeasure` transports
the restriction of the packet Haar measure along the inverse chart.
`RationalSupport.label` is the admissible isomorphism class of the
constituent for this measure.

Suppose the full branch of the packet operator is given by this
extension system. `indexTwo_supports` applies `supports_of_component`
to the system's irreducible constituent and nonzero inclusion map.
The normalized rank is the center exponent plus the number of omitted
roots. The rational series ensures that the support chosen for the
connected label has the correct cardinality, giving `Supports` for
that label's standard Levi. Independently, `indexTwo_rank` computes
the rank using the Levi at the specified subset itself, by the root
bijection and the rational character rank formula.

`indexTwo_computes` specializes the two character calculations of the
extension system to the same packet operator. This last step only
uses the identification of the full branch and needs no choice of
rational support. The construction presupposes an index-two system
and makes no such assumption for groups with trivial component group.
