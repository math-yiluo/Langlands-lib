# Classes at the added place

J. Arthur, *A stable trace formula I. General expansions*, §8,
pp. 104–107, compares a sum over bounded classes with a sum over
extensions of a datum. In the rearrangement of §10, pp. 139–140,
the same extension can be expressed using several flags. This module
relates these two ways of computing the terms in the rearrangement.

`StableLevel.classReindex` starts with a bijection from the bounded
classes of the splitting model to the classes in the product row. These
are the actual bounded classes for the enlargement of the group or of
its indicated Levi. The bijection must preserve the transfer factor and
the orbital value on each class. On each side the support is precisely
the locus where the factor is nonzero. Restricting the bijection to this
locus gives a `BoundedRow.Reindex`. In the ramified case,
`ramifiedIntegral` uses this restriction and the formula for the
transferred integral to give a presentation of the omitted term.

`SourceGeometry.ExtensionClasses` takes a local model of the §8 system
at the singleton added place for each class of Levi data. Each stable
label orbit index gives an element of this model. Bijections of bounded
classes as above are given for each product coordinate. Composing one
restricted bijection inversely with another gives `rowsOfClasses`.

For each extension orbit the space of its marked action is identified
with the individual extensions. The marked orbit must correspond to the
fibre of the classification map over that orbit. `extensions` restricts
these identifications and uses the disjoint union of the fibres to recover
the entire extension set. The coefficient on each extension is assumed
to be the ratio of fixed-centre orders. The stable value of the transported
element must agree with the stable integral on each flag of that orbit.

`addedOfClasses` gives the local data on the nonzero coefficient support.
It uses the preceding enumeration, identifies the row of the realized
representative, and recovers each flag coordinate from the embedding to
apply the stable value comparison. The construction assumes coefficient
recursion, the geometric parametrizations and the local model with these
identifications. It does not prove the local transfer inputs of the model.
