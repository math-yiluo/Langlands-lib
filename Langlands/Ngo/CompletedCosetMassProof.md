# Computing the mass of the integral Lie cosets

`Langlands.Ngo.completedCosetMass` proves `CompletedCosetMassStatement`.

Use the preservation of integrality given by `completedWeightedMass` for the lift of geometric Frobenius. Apply `lieCosetAction` with this automorphism and the conjugation hypothesis. This supplies the Picard action and permutation of the coset locus, their compatibility, and their formulas on representatives.

Take the twist coordinates from `completedWeightedMass`. The field of the orbit is separably closed and separable algebraic over the ground field, so `IsSepClosure.equiv` supplies a comparison with the chosen separable closure. For each such comparison use the cohomology transport and existence of parameters from `completedWeightedMass`.

Once the twisted skeleton is finite, `lieIntegralTest_spec` gives stability under integral elements and reflection of the original Lie lattice. With these hypotheses the coset locus presents itself by the identity equivalence. The two conditions on this presentation reduce to the formulas on representatives already obtained. The finiteness of the groupoid and both mass identities now follow from `completedWeightedMass`.
