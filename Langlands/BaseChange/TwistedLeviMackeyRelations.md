# The Mackey relations for twisted Jacquet descent

`hasLeviJacquetMackeyRelations_of_geometricExpansions` works over an arbitrary
characteristic-zero nonarchimedean local field `E` with an automorphism `σ`. It
fixes the induction transfers `CT` and the Jacquet lifts `L`. For each pair `C`,
`D` of proper refinements it assumes a finite family `R` of refinements of the
source `D` with the property `HasLeviDescentGeometricExpansion`: for every
admissible finite-length inducing pair on `D`, its relative induced distribution
on the ambient Levi product, precomposed with the descent test map `L C ∘ CT C`,
equals the sum over the family of the relative induced distributions of the
relative Jacquet modules of that pair along the `R i`, and for `C = D` the family
contains the whole source. The same finite family serves all inducing pairs. The
hypothesis is assumed twice, for inducing pairs at the coefficient universe and at
the universe of the relative induced function model. From these it proves
`HasLeviJacquetMackeyRelations`. The four parts come from the following results.

- `exists_leviDescentEnd` gives the descent endomorphisms of the proper induced span.
- `leviDescentMultiplicity` gives the coefficients, and `leviDescentMultiplicity_ne_zero`
  shows the diagonal ones are nonzero.
- `leviDescent_sub_multiplicity_mem_filtration` shows that each operator preserves
  each source piece modulo the next filtration step.
- `leviDescent_mul_mem_span` gives closure of the operators under composition.

`twistedLeviJacquetMackey_of_associatedInduction` derives
`TwistedLeviJacquetMackeyStatement` at universes `u`, `v`, `z`. It assumes
`TwistedLeviAssociatedInductionStatement`, the twisted trace equality for normalized
induction from Weyl-associated refinements, at the coefficient universe `z` and at
`max v z`. Starting from the supplied cyclic extension with its module topology, the
proof equips `E` with the valuation and local-field structure of a finite extension.
It passes to the characteristic-zero `p`-adic presentation
`CharZeroLocalField.padicField E` with the topological data
`CharZeroLocalField.topologicalData E`. It then applies
`exists_leviDescent_geometricTraceSum` at both universes, with the Borel and
topological instances on the Levi products passed explicitly.

This module therefore proves the Mackey statement conditionally: it states the two
association hypotheses and does not prove them.

The relations are those in Rogawski (1988), *Trace Paley–Wiener theorem in the
twisted case*, Lemma 8.2 and §9. They are also those of Bernstein–Deligne–Kazhdan
(1986), *Trace Paley–Wiener theorem for reductive p-adic groups*, §5.5.
