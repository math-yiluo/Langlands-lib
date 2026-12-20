# Computing the character on each fibre

`tableRestriction` proves `TableRestrictionStatement`. For each connected
index the fibre is finite and nonempty by the surjectivity assumption.
Transport its connected representation to the identity subgroup by
$\beta^{-1}$. Transport preserves irreducibility and admissibility.
`transportedTrace` applies the change of group formula for twisted
characters with identity operator. The two pushforwards of the measure
cancel, as do the two changes of coordinates of the test.

`restrictedTrace` computes the full trace of each extended test.
Admissibility restricts to the open identity subgroup. Apply
`Tempered.cosetRestriction` with the identity representative and the
identity endomorphism. The subgroup measure is the comap of the ambient
measure, so `BaseChange.twistedDistribution_one` gives the ordinary
restricted character without a scalar.

In the connected case the sum has one term and the equivalence of
representations identifies its trace. In the even orthogonal case the
chosen models are irreducible by construction. Equivalence would give
equality of their smooth isomorphism classes, hence equality of the
corresponding indices by injectivity in the fibre. The second formula of
`Tempered.cliffordRestriction` thus gives twice the connected character
on the outer average. `traceAverage` replaces that average by the supplied
test. For an invariant test this is immediate. For an invariant
representation, `Character.distribution_comp_automorphism` and equality
of characters of equivalent representations show that the two summands
in the average have identical traces.
