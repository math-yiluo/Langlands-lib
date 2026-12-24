# Transport of normalized subgroup measures through a proper Levi

The descent in Waldspurger, *À propos du lemme fondamental pondéré tordu*
(2009), §4.4, pp. 144–146, identifies the connected group stabilizer with
the Lie stabilizer in the connected centralizer of the torsion part. In
the application in §5.4, pp. 153–154, the group indexing the ordinary Lie
classes may be smaller than the neutral Levi centralizer.

`OrbitPair.Transport` records a topological group isomorphism from the
Lie stabilizer onto the moved subgroup, its ambient formula and closedness
of the image. `JordanPointWithInclusions.transport` constructs it using
`moved`, the closed immersion on rational points and the twisted chart.
The two subgroup inclusions suffice for this application of `moved`.

The original subgroup is closed by conjugation. `Transport.exists_pair`
pushes the stabilizer Haar measure forward to the moved subgroup and
then back by the inverse conjugation. Right invariance of the ambient
measure follows from reductivity through the ambient chart. The quotient
measure theorem applies to each closed subgroup and gives the two orbit
measures. The ambient formula identifies the pushed measure. Finally,
`Transport.standard` uses uniqueness of the orbit pair and preservation
of the largest compact subgroup under topological group isomorphisms.
When the Lie stabilizer gives that subgroup mass one, both group
stabilizer measures have the same normalization.
