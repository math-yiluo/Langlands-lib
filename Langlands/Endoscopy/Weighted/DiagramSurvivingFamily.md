# A single Lie index set for the surviving twists

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 152–154, the pairs \((y,X)\) in (2) can be indexed using the same
Lie representatives at all surviving \(y\) by (3). This module implements
the change of indices for the [rational class enumeration](DiagramMatchingClasses.md).
It takes that enumeration as input, together with the representatives for
the twists and a numbering of the surviving ones. `DiagramSurvivors`
uses the test that some rational left translate of the twist takes the
torsion point into the unit.

For each surviving index \(i\), give a map \(Z_i\) from a fixed type \(J\)
into the ambient geometric Lie algebra. The map must be injective with
image in the rational part of the transported geometric orbit. Its image
must meet every orbit of the rational neutral centralizer, with conjugate
values only at equal indices. These are the four conditions used by
`DiagramClassEnumeration.commonFamily`. In the application one chooses
integral representatives of the surviving twists and takes the \(Z_i\)
from one choice of representatives in the smaller Levi.

`RepresentsTwistedLieClasses.replace` uses the ranges of the new maps
on the selected subset and the original sets elsewhere. Thus it needs
no representatives from an empty rational locus outside that subset.
`diagramFibreEquiv` identifies \(J\) with the fibre of the resulting
pairs above \(i\) by \(k\mapsto(i,Z_i(k))\). `SurvivingClasses.reindex`
uses these equivalences over each numbered twist. It pulls back points,
labels and conjugating elements together, so the conjugacy, centralizer
and support properties hold for the new indices. Restricting the
equivalence of pairs to a label fibre gives `card_reindex`.

The resulting `DiagramSurvivingFamily` retains the images of both
rational stabilizers under the Levi embedding. Its point over \(i,k\)
is the image of \(\exp(Z_i(k))\,y_i\eta y_i^{-1}\). There is at least
one surviving twist and the corresponding fibre is finite, so \(J\) is
finite. If \(h\) is the number of surviving twists and \(m\) is the
relative index of the connected subgroup in the full rational
centralizer of the original label, then every **reached** label has
fibre size \(h/m\), with the product of that size and \(m\) equal to
\(h\). The construction transfers both equalities from the enumeration.
