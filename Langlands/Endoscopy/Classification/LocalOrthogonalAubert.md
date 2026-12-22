# Full orthogonal Aubert operators in every degree

`PacketTable.GeometricOperators` combines the connected rational charts
and the orthogonal extension complexes used in the virtual character
calculation of AGIKMS §5.4. This is an internal construction on a fixed
packet table. It requires rational point identifications for the connected
groups and `LocalGroup.ExtensionChart` for each positive-degree full
orthogonal group. Each extension chart supplies an ordered root set, the
index-two data and the hypotheses of `ExtensionSystem`, including the
complex and terminal representation conditions. Existence of these charts
is an input.

In degree zero the validity condition on an even orthogonal index forces
the split index. `TrivialEndpoint` identifies its rational point group as
trivial. `LocalGroup.zeroAubert` uses the single degree-zero term, with
the original smooth representative, rank zero, ordinary distribution
given by its Haar character, and zero outer distribution. Passing back
to isomorphism classes fixes the original label. Every test supported off
the distinguished subgroup is zero, which proves the outer comparison.
`endpoint_duality` and `endpoint_virtual` give the resulting sign one and
the component formula, respectively. This construction leaves the
distinction between the row index and the rational subgroup index to
`LocalIndex`.

`GeometricOperators.operators` selects these models and uses the existing
connected chart construction on the other groups. `full_computes` applies
the two character calculations of `ExtensionSystem.computes` in positive
degree and the trivial calculation in degree zero. Thus `computes` holds
for every group and every admissible irreducible class. `virtual` applies
this to an Aubert family with exactly the resulting duality, in any degree
range. Neither the support rank comparison with a parameter nor transfer
commutation is proved here.
