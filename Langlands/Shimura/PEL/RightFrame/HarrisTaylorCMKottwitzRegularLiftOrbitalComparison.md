# The orbital factor of a regular rational lift

`RegularLiftOrbitalComparisonStatement` gives equality of ordinary orbital
integrals for two rational lifts conjugate in the group of points over a
topological scalar ring. The reference centralizer is regular, the datum is
division, and the scalar point group is locally compact and Hausdorff. The
centralizer measures come from the same reference measure via the two rational
centralizer transports. Both quotient measures are compatible with these
pushforwards and the same left-invariant ambient measure.

`regularLiftCentralizer_eq_conj` first compares the two point maps. In the
scalar-extended algebra the rational conjugator to the first lift, followed by
the given conjugator, carries the reference to the second lift. Commutativity
of the regular centralizer identifies its conjugation with that of the
rational conjugator to the second lift. Injectivity of the underlying unit
map then gives equality of the similitude points.

`regularLiftOrbitalComparison` composes the first pushforward with this
conjugation. It transports the quotient by left translation using
`isCompatible_map_twistedConj` with identity twist, identifies the quotient by
`IsCompatible.unique`, and applies `twistedOrbitalIntegral_map_conj`.

The scalar ring can be the completion at \(p\) or the prime-to-\(p\) adeles.
The agreement with the diagonal maps lets the same argument use the centralizers
written using the projections of the finite adelic diagonal. This is the
conjugacy invariance of the finite orbital factors in the product formula
of Kottwitz, *Shimura varieties and \(\lambda\)-adic representations*, Invent.
Math. 108 (1992), equations (5.1)–(5.2), with explicit measure transport.
