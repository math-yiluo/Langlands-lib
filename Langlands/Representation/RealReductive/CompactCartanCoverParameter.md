# Pulling regular Harish-Chandra parameters back through a cover

The covering argument for discrete series in Knapp (1986), Theorem 9.20,
printed pp. 310–311, motivates this comparison. For a compact Cartan cover of
connected groups, `cartanProjection` restricts the covering homomorphism to the
Cartan subgroups. The inverse image description of the Cartan subgroup ensures
that this restriction takes values in the downstairs Cartan subgroup.

* `pullback_integral` precomposes a continuous character with this restriction.
  Compatibility of the two exponentials identifies its differential with the
  pullback of the original form.
* `rho_positiveRootsOfForm` transports the half sum along the bijection of
  positive roots defined by a form. This step only requires the two Cartan
  hypotheses and the covering data.
* `pullback_parameter` first checks regularity by expressing the pairing with
  each lifted root as a positive multiple of its downstairs value. The lifted
  parameter is dominant for the positive system it defines. In that system,
  subtracting the half sum gives the pullback of the corresponding integral
  difference downstairs, so the first result supplies analytic integrality.
