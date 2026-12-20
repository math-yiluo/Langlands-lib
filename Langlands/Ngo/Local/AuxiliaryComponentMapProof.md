# Proof of the cameral formula for the auxiliary component map

`Langlands.Ngo.Local.auxiliaryComponentMap` proves the comparison underlying
Ngô, §3.9.6, pp. 52–53, by computing the component map on loop representatives.

The lemma `auxiliaryCameralClass` carries out the comparison of classes.
Choose a common tame coordinate, primitive root and generator. Lift the
source class to a cocharacter \(y\) by surjectivity of the coinvariant
projection. The source `HasCameralClass` hypothesis gives the valuation
formula and the leading coefficient formula for \(y\). For an auxiliary
character \(b\), evaluate both formulas on its restriction. Restriction
commutes with the cyclic sum and cyclic weight by `restrict_cyclicSum`
and `restrict_cyclicWeight`. In particular, if the cyclic sum of \(b\)
vanishes, that of its restriction vanishes too, so the leading coefficient
formula applies. By duality between restriction and cocharacter inclusion,
the two formulas give precisely the tests for `embed D y` on the target.
The target `HasCameralClass` hypothesis and `coinvariantMap_mk` now identify
the target class with the image of the source class.

Every geometric component has a point representative by `componentGroup_spec`,
and every such point has a loop representative by `picardLoop_surjective`.
For that loop, `extendClass_ofLoop` identifies the extension of the framed
torsor with the class of the image loop. The calculation above therefore
applies to every component. The forward implication for the range follows
by taking the class of a preimage. For the converse, lift a lattice preimage
through the source equivalence and use injectivity of the target equivalence.
