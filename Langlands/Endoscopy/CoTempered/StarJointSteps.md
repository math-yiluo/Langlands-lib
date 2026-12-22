# A common Jacquet row for the four cases of scalar induction

`StarJointStepsStatement` is a conditional consequence of the branch
comparisons in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §§7.2–7.6,
pp. 122–136. The formulation with packet tables and a degree bound is internal.

Fix a local system, a group index $G$, a common field for the standard
modules, and a family of Aubert rows up to the degree of $G$. Assume
the tempered input, table pairings, spectral separation in range, the
label, coordinate and component comparisons in `StarRowModels`, and a
label type equivalent to the irreducible Weil labels of the common field.
`StarJointLemmas` specifies the matching, initial, first derivative and
Jacquet implications used in the construction.

On the degree restriction, `StarJointModels` asks for Jacquet operators
after the Weil labels have been made surjective and the row labels have
been chosen. At each resulting matched row a single choice of parabolics
must give the following data.

* In the almost supercuspidal case there is an `InitialBranchComparison`.
* Otherwise there is a `StarFirstModel` for the selected tempered occurrence.
* `JacquetRecursion` supplies the data on the actual ascent in case (a),
  including the endpoint alternative, and on the predecessor in case (b).
* In the noninitial case (c), `StarPacketMixed` supplies a marked occurrence
  with smaller factor rank, the action on its presentation, specialization,
  the diagram identity and the implication back to the original equation.
  This condition leaves open the construction of the map used for the
  comparison.

The conclusion is existence of `StarPacketSteps` throughout the prescribed
range of the restricted system, including labelings that are only injective.
The hypotheses do not assert the scalar equation for the mixed replacement.
