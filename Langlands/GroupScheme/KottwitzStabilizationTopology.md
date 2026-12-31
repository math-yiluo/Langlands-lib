# Topology on the stabilized spaces

`LinearStabilization.continuous` converts an algebraic stabilization to
`NormStabilization`. The statement allows arbitrary module topologies on
the two spaces and pulls both functions back to a common additive space
along given additive homeomorphisms. This formulation allows the common
space to grow by a pair of variables at every induction step.

At length zero linearity gives continuity of the isometry and its inverse
for the module topologies. Compose with the two given homeomorphisms to
obtain an additive homeomorphism of the common space.

At a step choose the module topology on the finite extension $E/K$.
`LocalField.FiniteExtension.isLocalField_of_isModuleTopology` equips
this topology with a compatible local field structure. The linear
functional is continuous. The definition of `NormStabilization` takes its
auxiliary fields in universe zero, so use `LocalFieldTheory.smallLocalField`
and the transported local field on `Shrink E`. Send the coefficients along
the field isomorphism and precompose the functional with the inverse.
This preserves surjectivity and continuity. Any representation of the
new multiplier would transport back to one of the original multiplier.

Take products of the two homeomorphisms with two copies of the inverse
field isomorphism and apply the induction hypothesis. The identity `pull`
expresses the compatibility of the two formulas for the added forms, by
preservation of multiplication, powers and subtraction.
